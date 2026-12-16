import WNPlanePumpFiber

/-! A finite family of hole-component patterns suffices for pumping every
visible fiber of a fixed grammar, independently of the visible word. -/
namespace WNPlane.Contexts
open WellNestedMCFG
variable {T B N A : Type}

def varWord : T⊕ℕ → List ℕ := Sum.elim (fun _ => []) (fun n => [n])
def shape (terms : Tuple (T⊕ℕ)) := mapWords varWord terms

private theorem shape_size (m : ℕ→ℕ) (terms : Tuple (T⊕ℕ)) :
    size m (shape terms)=size (vweight m) terms := by
  rw [shape,size_map]
  congr 1
  funext s
  cases s <;> simp [varWord,vweight]

private theorem value_mem (m : A→ℕ) {x : A} {w : List A} (hx : x∈w) : m x≤WellNestedWordProblem.MCFG.value m w := by
  induction w with
  | nil => simp at hx
  | cons a w ih => rcases List.mem_cons.mp hx with rfl|hl <;> simp only [WellNestedWordProblem.MCFG.value_cons]; omega; have := ih hl; omega

private theorem val_quiet (m : A→ℕ) (w : List A) (q : ∀a∈w,m a=0) : WellNestedWordProblem.MCFG.value m w=0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [WellNestedWordProblem.MCFG.value_cons,q a (by simp),Nat.zero_add]
    exact ih fun x hx => q _ (by simp [hx])

def patterns (k : ℕ) : List (Tuple ℕ) := lists (lists (List.range k) k) k

theorem shape_mem {G : Grammar T N} {a : N} (F : Ctx G a a) : shape F.terms∈patterns (G.arity a) := by
  apply mem_lists
  · simpa [shape,mapWords] using F.length.le
  · intro w hw
    have total : (shape F.terms).flatten.length=G.arity a := by
      rw [←value_one,←size,shape_size,F.conserved,value_one,List.length_range]
    apply mem_lists _ _ _ ((part_length_le _ _ hw).trans_eq total)
    intro j hj
    by_contra hm
    let penalty (i : ℕ) := if i=j then 1 else 0
    have z := val_quiet penalty (List.range (G.arity a)) (by intro i hi; have ne : i≠j := fun eq => hm (eq ▸ hi); simp [penalty,ne])
    have bound := value_mem penalty (List.mem_flatten.mpr ⟨w,hw,hj⟩)
    change penalty j ≤ size penalty (shape F.terms) at bound
    rw [shape_size,F.conserved,z] at bound
    simp [penalty] at bound

theorem visible_action (f : T→List B) (terms : Tuple (T⊕ℕ)) (xs : Tuple T) :
    mapWords f (plug terms xs)=mapWords (block f (mapWords f xs)) terms := by
  rw [plug,map_comp]
  congr 1
  funext s
  cases s with
  | inl t => simp [block]
  | inr i => exact (getD_map (List.flatMap f) xs i []).symm

def Quiet (f : T→List B) (terms : Tuple (T⊕ℕ)) : Prop :=
  size (tweight (fun t => (f t).length)) terms=0

theorem quiet_of_fixed {G : Grammar T N} {a : N} (F : Ctx G a a) (f : T→List B) (xs : Tuple T)
    (arity : xs.length=G.arity a) (fix_ : mapWords f (plug F.terms xs)=mapWords f xs) : Quiet f F.terms := by
  have v := congrArg (size (fun _ => (1:ℕ))) fix_
  simp only [size_map,value_one,plug_size F _ _ arity] at v
  unfold Quiet; omega

theorem quiet_action {f : T→List B} {terms : Tuple (T⊕ℕ)} (sil : Quiet f terms) (ws : Tuple B) :
    mapWords (block f ws) terms = mapWords (fun i => ws.getD i []) (shape terms) := by
  rw [shape,map_comp]
  unfold mapWords
  apply List.map_congr_left
  intro w hw
  apply List.flatMap_congr
  intro s hs
  cases s with
  | inr i => simp [block,varWord]
  | inl t =>
    have b := value_mem (tweight (fun t => (f t).length)) (List.mem_flatten.mpr ⟨w,hw,hs⟩)
    change (f t).length≤size _ terms at b
    rw [sil] at b
    simpa [block,varWord] using List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)

def Admits {G : Grammar T N} (f : T→List B) (m : T→ℕ) (a : N) (pat : Tuple ℕ) (h : ℕ) : Prop :=
  ∃ F : Ctx G a a, shape F.terms=pat ∧ Quiet f F.terms ∧ size (tweight m) F.terms=h ∧ 0<h

noncomputable def increment {G : Grammar T N} (f : T→List B) (m : T→ℕ) (a : N) (p : Tuple ℕ) : ℕ := by
  classical
  exact if h : ∃i, Admits (G:=G) f m a p i then Nat.find h else 0

private theorem increment_spec {G : Grammar T N} (f : T→List B) (m : T→ℕ) (a : N) (p : Tuple ℕ)
    (h : ∃i, Admits (G:=G) f m a p i) : Admits (G:=G) f m a p (increment (G:=G) f m a p) := by
  classical
  simpa [increment,h] using Nat.find_spec h

noncomputable def steps [Fintype N] (G : Grammar T N) (f : T→List B) (m : T→ℕ) : List ℕ :=
  (Finset.univ.toList : List N).flatMap fun a => (patterns (G.arity a)).map (increment (G:=G) f m a)

/-- Every sufficiently large marked yield can be augmented by one of a fixed
finite list of positive increments without changing its visible tuple. -/
theorem uniform_fiber [Fintype B] [Fintype N] (G : Grammar T N) (wn : G.WellNested) (f : T→List B)
    (m : T→ℕ) {s : State T N} (d : G.Derives s.1 s.2) (L : ℕ)
    (len : (color f s).2.flatten.length≤L)
    (large : (base G m)^((colors (B:=B) G L).length+1)<size m s.2) :
    ∃ h∈steps G f m, 0<h ∧ ∃ ys, G.Derives s.1 ys ∧ mapWords f ys=mapWords f s.2 ∧
      size m ys=size m s.2+h := by
  classical
  obtain ⟨a,xs,F,hx,fix_,lt⟩ := repetition G wn f m d L len large
  obtain ⟨dx,O,ho⟩ := hx
  have ax := dx.arity
  have quiet := quiet_of_fixed F f xs ax fix_
  let pat := shape F.terms
  let h := increment (G:=G) f m a pat
  have pos : 0<size (tweight m) F.terms := by rw [plug_size F m xs ax] at lt; omega
  obtain ⟨I,hI,sil,cost,hi⟩ := increment_spec f m a pat ⟨_,F,rfl,quiet,rfl,pos⟩
  have fi : mapWords f (plug I.terms xs)=mapWords f xs := by
    rw [visible_action,quiet_action sil,hI]
    exact (quiet_action quiet _).symm.trans ((visible_action f F.terms xs).symm.trans fix_)
  have di := I.generate xs dx
  refine ⟨h,List.mem_flatMap.mpr ⟨a,by simp,List.mem_map.mpr ⟨pat,shape_mem F,rfl⟩⟩,hi,
    plug O.terms (plug I.terms xs),O.generate _ di,?_,?_⟩
  · rw [←ho,visible_action f O.terms (plug I.terms xs),visible_action f O.terms xs,fi]
  · rw [←ho,plug_size O m _ di.arity,plug_size O m _ ax,plug_size I m _ ax,cost]
    omega

end WNPlane.Contexts
