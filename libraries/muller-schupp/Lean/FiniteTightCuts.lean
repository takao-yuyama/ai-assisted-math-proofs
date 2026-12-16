import Std

/-! Finiteness of bounded tight cuts separating any fixed pair, the local
finiteness argument behind Diekert–Weiß Lemmas 3.2 and 3.4. Both directions of
an edge may occur in the boundary list, so the convention changes bounds by
at most a factor of two on a simple undirected graph. -/
namespace MullerSchupp.FiniteTightCuts

variable {X : Type}
abbrev Arc (X : Type) := X × X

inductive Trail (adj : X → X → Prop) : X → List (Arc X) → X → Prop where
  | nil (x) : Trail adj x [] x
  | cons {x y z es} : adj x y → Trail adj y es z → Trail adj x ((x,y)::es) z

theorem Trail.append {adj : X → X → Prop} {x y z as bs} (p : Trail adj x as y) (q : Trail adj y bs z) :
    Trail adj x (as++bs) z := by induction p with | nil => exact q | cons e _ ih => exact .cons e (ih q)

theorem Trail.arc {adj : X → X → Prop} {x y es} (p : Trail adj x es y) {e} (he : e ∈ es) : adj e.1 e.2 := by
  induction p with
  | nil => simp at he
  | cons a _ ih => rcases List.mem_cons.mp he with rfl | tail; exact a; exact ih tail

theorem Trail.cross {adj : X → X → Prop} {x y es} (p : Trail adj x es y) (f : X → Bool)
    (diff : f x≠f y) : ∃ e ∈ es, f e.1≠f e.2 := by
  induction p with
  | nil => contradiction
  | @cons x z y es edge rest ih =>
    by_cases first : f x=f z
    · obtain ⟨e,member,d⟩ := ih (fun eq => diff (first.trans eq))
      exact ⟨e,List.mem_cons_of_mem _ member,d⟩
    · exact ⟨(x,z),by simp,first⟩

def Tight (adj : X → X → Prop) (f : X → Bool) :=
  ∀ x y, f x=f y → ∃ es, Trail adj x es y ∧ ∀ e ∈ es, f e.1=f e.2

def BoundaryBound (adj : X → X → Prop) (k : Nat) (f : X → Bool) :=
  ∃ bs : List (Arc X), bs.length≤k ∧ ∀ e : Arc X, adj e.1 e.2 → f e.1≠f e.2 → e ∈ bs

def Avoids (ban es : List (Arc X)) := ∀ e ∈ es, e ∉ ban

def AvoidPath (adj : X → X → Prop) (ban : List (Arc X)) (x y : X) :=
  ∃ es, Trail adj x es y ∧ Avoids ban es

theorem AvoidPath.trans {adj : X → X → Prop} {ban x y z} (p : AvoidPath adj ban x y) (q : AvoidPath adj ban y z) :
    AvoidPath adj ban x z := by
  obtain ⟨as,p,ha⟩ := p; obtain ⟨bs,q,hb⟩ := q
  exact ⟨as++bs,p.append q,fun e he => (List.mem_append.mp he).elim (ha e) (hb e)⟩

theorem same_side_path {adj : X → X → Prop} {f : X → Bool} (tight : Tight adj f)
    {ban : List (Arc X)} (crossing : ∀ e ∈ ban, f e.1≠f e.2) {x y} (same : f x=f y) :
    AvoidPath adj ban x y := by
  obtain ⟨es,path,safe⟩ := tight _ _ same
  exact ⟨es,path,fun e he blocked => crossing e blocked (safe e he)⟩

/-- Adding one crossing edge to the prescribed boundary reduces the remaining
budget by one. The branching edges come from a single finite detour. -/
theorem list_separators (adj : X → X → Prop) (x y : X) (k : Nat) :
    ∃ fs : List (X → Bool), ∀ f, Tight adj f → BoundaryBound adj k f →
      f x=false → f y=true → f ∈ fs := by
  classical
  let Candidates (ban : List (Arc X)) (f : X → Bool) := Tight adj f ∧ BoundaryBound adj k f ∧
    f x=false ∧ f y=true ∧ ∀ e ∈ ban, adj e.1 e.2 ∧ f e.1≠f e.2
  have enumerate (s : Nat) : ∀ ban : List (Arc X), ban.Nodup → k≤ban.length+s →
      ∃ fs : List (X → Bool), ∀ f, Candidates ban f → f ∈ fs := by
    induction s with
    | zero =>
      intro ban distinct budget
      by_cases existsCut : ∃ f, Candidates ban f
      · obtain ⟨f,good⟩ := existsCut
        obtain ⟨_,⟨edges,cap,atEdge⟩,_,_,actual⟩ := good
        have noPath : ¬AvoidPath adj ban x y := by
          rintro ⟨es,path,avoids⟩
          obtain ⟨e,he,change⟩ := path.cross f (by simp_all)
          have unseen := avoids e he
          have size := (List.nodup_cons.mpr ⟨unseen,distinct⟩).length_le_of_subset (l₂ := edges) (by
            intro a ha; rcases List.mem_cons.mp ha with rfl | present
            · exact atEdge _ (path.arc he) change
            · exact atEdge _ (actual _ present).1 (actual _ present).2)
          simp only [List.length_cons] at size; omega
        let label (z : X) := !decide (AvoidPath adj ban x z)
        refine ⟨[label],?_⟩
        rintro g ⟨tight,_,left,right,cuts⟩
        apply List.mem_singleton.mpr; apply funext; intro z
        have iff : AvoidPath adj ban x z ↔ g z=false := by
          constructor
          · intro toZ; cases zSide : g z
            · rfl
            · exact False.elim (noPath (toZ.trans (same_side_path tight (fun e he => (cuts e he).2) (zSide.trans right.symm))))
          · intro zSide; exact same_side_path tight (fun e he => (cuts e he).2) (left.trans zSide.symm)
        cases gz : g z <;> simp [label,iff,gz]
      · exact ⟨[],fun f c => False.elim (existsCut ⟨f,c⟩)⟩
    | succ s ih =>
      intro ban distinct budget
      by_cases pathExists : AvoidPath adj ban x y
      · obtain ⟨es,path,avoids⟩ := pathExists
        have lower (e : Arc X) (he : e ∈ es) := ih (e::ban) (List.nodup_cons.mpr ⟨avoids e he,distinct⟩) (by simp; omega)
        let lists (e : Arc X) := if he : e ∈ es then Classical.choose (lower e he) else []
        refine ⟨es.flatMap lists,?_⟩
        intro f candidate
        obtain ⟨tight,cap,left,right,prescribed⟩ := candidate
        obtain ⟨e,he,change⟩ := path.cross f (by simp [left,right])
        apply List.mem_flatMap.mpr; refine ⟨e,he,?_⟩
        have more : Candidates (e::ban) f := by
          refine ⟨tight,cap,left,right,?_⟩; intro a ha
          rcases List.mem_cons.mp ha with rfl | old
          · exact ⟨path.arc he,change⟩
          · exact prescribed a old
        simpa only [lists,dite_eq_left he] using Classical.choose_spec (lower e he) f more
      · let label (z : X) := !decide (AvoidPath adj ban x z)
        refine ⟨[label],?_⟩
        rintro g ⟨tight,_,left,right,cuts⟩
        apply List.mem_singleton.mpr; apply funext; intro z
        have iff : AvoidPath adj ban x z ↔ g z=false := by
          constructor
          · intro toZ; cases zSide : g z
            · rfl
            · exact False.elim (pathExists (toZ.trans (same_side_path tight (fun e he => (cuts e he).2) (zSide.trans right.symm))))
          · intro zSide; exact same_side_path tight (fun e he => (cuts e he).2) (left.trans zSide.symm)
        cases gz : g z <;> simp [label,iff,gz]
  obtain ⟨xs,all⟩ := enumerate k [] (by simp) (by simp)
  exact ⟨xs,fun f tight bound a b => all f ⟨tight,bound,a,b,by simp⟩⟩

end MullerSchupp.FiniteTightCuts
