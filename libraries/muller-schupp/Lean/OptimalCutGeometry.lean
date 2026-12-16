import OptimalCutScore

/-! Finite-boundary cuts evaluated on escaping rays. Minimizing the number
of boundary arcs among cuts separating two rays makes both sides connected. -/
namespace MullerSchupp.OptimalCutGeometry
open MullerSchupp.FiniteTightCuts MullerSchupp.OptimalCutScore
variable {X : Type} {adj : X → X → Prop}

def Symmetric (adj : X → X → Prop) := ∀ {a b}, adj a b → adj b a
def Connected (adj : X → X → Prop) := ∀ x y, ∃ es, Trail adj x es y

structure Ray (adj : X → X → Prop) where
  pt : Nat → X
  step : ∀ n, adj (pt n) (pt (n+1))
  escapes : ∀ xs : List X, ∃ N, ∀ n≥N, pt n ∉ xs

def Eventually (r : Ray adj) (f : Cut X) (b : Bool) := ∃ M, ∀ n≥M, f (r.pt n)=b

theorem eventual_unique {r : Ray adj} {f : Cut X} {a b} (one : Eventually r f a) (two : Eventually r f b) : a=b := by
  obtain ⟨m,left⟩ := one; obtain ⟨n,right⟩ := two
  exact (left (max m n) (Nat.le_max_left ..)).symm.trans (right _ (Nat.le_max_right ..))

theorem eventual_cut (r : Ray adj) {f : Cut X} (finite : MullerSchupp.CutCard.Finite (Boundary adj f)) : ∃ b, Eventually r f b := by
  obtain ⟨edges,all⟩ := finite
  obtain ⟨N,off⟩ := r.escapes (edges.map Prod.fst)
  refine ⟨f (r.pt N),N,?_⟩
  intro n hn; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases same : f (r.pt (N+j))=f (r.pt (N+j+1))
    · exact same.symm.trans (ih (by omega))
    · have hit := all (r.pt (N+j),r.pt (N+j+1)) ⟨r.step _,same⟩
      exact False.elim (off _ (by omega) (List.mem_map.mpr ⟨_,hit,rfl⟩))

theorem eventually_neg {r : Ray adj} {f : Cut X} {b : Bool} (ok : Eventually r f b) :
    Eventually r (neg f) (!b) := by obtain ⟨N,yes⟩ := ok; exact ⟨N,fun n hn => by simp [neg,yes n hn]⟩

theorem eventually_and {r : Ray adj} {f g : Cut X} {a b : Bool}
    (one : Eventually r f a) (two : Eventually r g b) : Eventually r (both f g) (a&&b) := by
  obtain ⟨m,left⟩ := one; obtain ⟨n,right⟩ := two
  exact ⟨max m n,fun j hj => by simp [both,left j (by omega),right j (by omega)]⟩

def Splits (r s : Ray adj) (f : Cut X) := ∃ b, Eventually r f b ∧ Eventually s f (!b)

theorem split_neg {r s : Ray adj} {f : Cut X} (h : Splits r s f) : Splits r s (neg f) := by
  obtain ⟨b,p,q⟩ := h; exact ⟨!b,eventually_neg p,eventually_neg q⟩

theorem boundary_neg (f : Cut X) : Boundary adj (neg f)=Boundary adj f := by
  funext e; apply propext; simp only [Boundary,neg]; cases f e.1 <;> cases f e.2 <;> simp

def Component (f : Cut X) (x y : X) := ∃ es, Trail adj x es y ∧ ∀ e ∈ es, f e.1=f e.2

theorem Component.refl (f : Cut X) (x : X) : Component (adj := adj) f x x := ⟨[],.nil _,by simp⟩

theorem Component.edge {f : Cut X} {x y : X} (edge : adj x y) (same : f x=f y) : Component (adj := adj) f x y :=
  ⟨[(x,y)],.cons edge (.nil _),by intro e he; obtain rfl := List.mem_singleton.mp he; exact same⟩

theorem Component.trans {f : Cut X} {x y z : X} (p : Component (adj := adj) f x y) (q : Component (adj := adj) f y z) :
    Component (adj := adj) f x z := by
  obtain ⟨as,path,a⟩ := p; obtain ⟨bs,next,b⟩ := q
  exact ⟨as++bs,path.append next,fun e he => (List.mem_append.mp he).elim (a e) (b e)⟩

theorem Component.rev (sym : Symmetric adj) {f : Cut X} {x y : X} (p : Component (adj := adj) f x y) :
    Component (adj := adj) f y x := by
  obtain ⟨es,path,steady⟩ := p
  induction path with
  | nil => exact .refl _ _
  | @cons x z y es first _ ih =>
    exact (ih (fun e h => steady _ (List.mem_cons_of_mem _ h))).trans
      (.edge (sym first) ((steady (x,z) (by simp)).symm))

theorem Component.same {f : Cut X} {x y : X} (p : Component (adj := adj) f x y) : f x=f y := by
  obtain ⟨es,path,steady⟩ := p
  induction path with
  | nil => rfl
  | @cons x z y es first _ ih => exact (steady (x,z) (by simp)).trans (ih (fun e h => steady _ (List.mem_cons_of_mem _ h)))

theorem ray_component (r : Ray adj) {f : Cut X} {b : Bool} {n : Nat} (steady : ∀ k≥n, f (r.pt k)=b) :
    ∀ k≥n, Component (adj := adj) f (r.pt n) (r.pt k) := by
  intro k hk; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => exact .refl _ _
  | succ j ih => exact (ih (by omega)).trans (.edge (r.step _) ((steady _ (by omega)).trans (steady _ (by omega)).symm))

theorem first_crossing {x y es} (path : Trail adj x es y) (f : Cut X) (diff : f x≠f y) :
    ∃ e : Arc X, Boundary adj f e ∧ Component (adj := adj) f x e.1 := by
  induction path with
  | nil => contradiction
  | @cons x z y es first _ ih =>
    by_cases change : f x=f z
    · obtain ⟨e,cross,tail⟩ := ih (fun eq => diff (change.trans eq)); exact ⟨e,cross,(Component.edge first change).trans tail⟩
    · exact ⟨(x,z),⟨first,change⟩,.refl _ _⟩

theorem card_strict_sub {P Q : X → Prop} (finite : MullerSchupp.CutCard.Finite Q) (sub : ∀x,P x → Q x)
    {a : X} (extra : Q a) (away : ¬P a) : MullerSchupp.CutCard.card P<MullerSchupp.CutCard.card Q := by
  have fp := MullerSchupp.CutCard.mono sub finite
  have ps := MullerSchupp.CutCard.elements_spec fp
  have qs := MullerSchupp.CutCard.elements_spec finite
  have bound := (List.nodup_cons.mpr ⟨(fun h => away ((ps.2 _).mp h)),ps.1⟩).length_le_of_subset
    (l₂ := MullerSchupp.CutCard.elements Q) (by intro x hx; rcases List.mem_cons.mp hx with rfl | h; exact (qs.2 _).mpr extra; exact (qs.2 _).mpr (sub _ ((ps.2 _).mp h)))
  change (MullerSchupp.CutCard.elements P).length<(MullerSchupp.CutCard.elements Q).length
  simp only [List.length_cons] at bound; omega

def Minimum (r s : Ray adj) (f : Cut X) :=
  MullerSchupp.CutCard.Finite (Boundary adj f) ∧ Splits r s f ∧
  ∀ g, MullerSchupp.CutCard.Finite (Boundary adj g) → Splits r s g → weight adj f≤weight adj g

theorem min_neg {r s : Ray adj} {f : Cut X} (opt : Minimum r s f) : Minimum r s (neg f) := by
  refine ⟨by simpa only [boundary_neg] using opt.1,split_neg opt.2.1,?_⟩
  intro g fg sep
  simpa only [weight,boundary_neg] using opt.2.2 g fg sep

theorem min_side (sym : Symmetric adj) (connected : Connected adj) {r s : Ray adj} {f : Cut X}
    (opt : Minimum r s f) (p q : Ray adj) (fgood : Eventually p f true)
    (gbad : Eventually q f false) (orientation : (p=r ∧ q=s) ∨ (p=s ∧ q=r)) :
    ∀ x y, f x=true → f y=true → Component (adj := adj) f x y := by
  classical
  obtain ⟨N,yes⟩ := fgood
  let anchor := p.pt N
  have atAnchor : f anchor=true := yes N (by omega)
  have all (x : X) (hx : f x=true) : Component (adj := adj) f anchor x := by
    by_cases inside : Component (adj := adj) f anchor x
    · exact inside
    · apply False.elim
      let c (y : X) : Bool := decide (Component (adj := adj) f anchor y)
      have sub (e : Arc X) (cross : Boundary adj c e) : Boundary adj f e := by
        refine ⟨cross.1,?_⟩; intro steady
        have go := Component.edge cross.1 steady
        have iff : Component (adj := adj) f anchor e.1 ↔ Component (adj := adj) f anchor e.2 :=
          ⟨fun a => a.trans go,fun b => b.trans (go.rev sym)⟩
        exact cross.2 (by simp [c,iff])
      have finite := MullerSchupp.CutCard.mono sub opt.1
      have tail := ray_component p yes
      have cgood : Eventually p c true := ⟨N,fun k hk => by simp [c,anchor,tail k hk]⟩
      obtain ⟨L,no⟩ := gbad
      have cbad : Eventually q c false := by
        refine ⟨L,?_⟩; intro i hi
        have bad : ¬Component (adj := adj) f anchor (q.pt i) := fun co => by
          have eq := co.same; rw [atAnchor,no i hi] at eq; contradiction
        simp [c,bad]
      have separates : Splits r s c := by
        rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨true,cgood,cbad⟩
        · exact ⟨false,cbad,cgood⟩
      obtain ⟨es,path⟩ := connected x (q.pt L)
      obtain ⟨e,cross,inX⟩ := first_crossing path f (by rw [hx,no L (by omega)]; decide)
      have away : ¬Boundary adj c e := by
        have notA : ¬Component (adj := adj) f anchor e.1 := fun co => inside (co.trans (inX.rev sym))
        have notB : ¬Component (adj := adj) f anchor e.2 := by
          intro co
          have sameA := inX.same
          have sameB := co.same
          exact cross.2 (sameA.symm.trans (hx.trans (atAnchor.symm.trans sameB)))
        simp [Boundary,c,notA,notB]
      have strict := card_strict_sub opt.1 sub cross away
      exact (Nat.not_lt_of_ge (opt.2.2 c finite separates)) strict
  intro x y hx hy; exact ((all x hx).rev sym).trans (all y hy)

theorem min_tight (sym : Symmetric adj) (connected : Connected adj) {r s : Ray adj} {f : Cut X}
    (opt : Minimum r s f) : Tight adj f := by
  obtain ⟨b,one,two⟩ := opt.2.1
  have positive (f : Cut X) (opt : Minimum r s f) {b : Bool} (one : Eventually r f b) (two : Eventually s f (!b)) :
      ∀ x y, f x=true → f y=true → Component (adj := adj) f x y := by
    cases b with
    | true => exact min_side sym connected opt r s one two (Or.inl ⟨rfl,rfl⟩)
    | false => exact min_side sym connected opt s r two one (Or.inr ⟨rfl,rfl⟩)
  have pos := positive f opt one two
  have minus := positive (neg f) (min_neg opt) (eventually_neg one) (eventually_neg two)
  intro x y same; cases fx : f x with
  | true => exact pos x y fx (same.symm.trans fx)
  | false =>
    obtain ⟨es,path,steady⟩ := minus x y (by simp [neg,fx]) (by simp [neg,← same,fx])
    refine ⟨es,path,?_⟩
    intro e he
    have yes := steady e he
    cases a : f e.1 <;> cases b : f e.2 <;> simp_all [neg]

end MullerSchupp.OptimalCutGeometry
