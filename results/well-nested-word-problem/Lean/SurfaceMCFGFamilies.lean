import SurfaceMCFGChains

/-! Finite Boolean assignments with prescribed support. Injectivity upon
restriction to another finite set gives the usual dimension inequality. -/
namespace WellNestedWordProblem.SurfaceMCFG.Families

def Supported (l : List A) (f : A→Bool) := ∀x,x∉l→f x=false
noncomputable def setAt (a : A) (b : Bool) (f : A→Bool) := open Classical in
  fun x => if x=a then b else f x

noncomputable def assignments : List A→List (A→Bool)
  | [] => [fun _ => false]
  | a::l => (assignments l).map (setAt a false) ++ (assignments l).map (setAt a true)

theorem mem_assignments (l : List A) (f : A→Bool) : f∈assignments l ↔ Supported l f := by
  classical
  induction l generalizing f with
  | nil =>
    constructor
    · intro h; obtain rfl := List.mem_singleton.mp h; exact fun _ _ => rfl
    · intro h; exact List.mem_singleton.mpr (funext (fun x => h x (by simp)))
  | cons a l ih =>
    constructor
    · intro h
      have how (b : Bool) (h : f∈(assignments l).map (setAt a b)) : Supported (a::l) f := by
        obtain ⟨z,mem,rfl⟩ := List.mem_map.mp h
        intro x out
        exact (ite_eq_right (fun eq => False.elim (out (by simp [eq])))).trans ((ih _).mp mem _ (fun p => out (by simp [p])))
      exact (List.mem_append.mp h).elim (how false) (how true)
    · intro h
      let base := setAt a false f
      have info : base∈assignments l := (ih _).mpr (by
        intro x late
        by_cases eq : x=a <;> simp [base,setAt,eq]
        exact h x (by simp [eq,late]))
      have res : setAt a (f a) base=f := by
        funext x; by_cases eq : x=a <;> simp [base,setAt,eq]
      cases e : f a
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨base,info,e ▸ res⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨base,info,e ▸ res⟩)

theorem length_assignments (l : List A) : (assignments l).length=2^l.length := by
  induction l with | nil => rfl | cons a l ih => simp [assignments,ih,Nat.pow_succ]; omega

theorem nodup_map_on (l : List A) (h : l.Nodup) (f : A→B)
    (inj : ∀x∈l,∀y∈l,f x=f y→x=y) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih nd (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    rintro mem
    obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
    exact out ((inj y (by simp [hy]) a (by simp) e) ▸ hy)

theorem nodup_assignments (l : List A) (nd : l.Nodup) : (assignments l).Nodup := by
  classical
  induction l with
  | nil => simp [assignments]
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have inj (b : Bool) (p : A→Bool) (hp : p∈assignments l) (q : A→Bool) (hq : q∈assignments l)
        (eq : setAt a b p=setAt a b q) : p=q := by
      funext x
      by_cases e : x=a
      · subst x; rw [(mem_assignments _ _).mp hp _ fresh,(mem_assignments _ _).mp hq _ fresh]
      · simpa [setAt,e] using congrFun eq x
    rw [assignments,List.nodup_append]
    refine ⟨nodup_map_on _ (ih tail) _ (inj false),nodup_map_on _ (ih tail) _ (inj true),?_⟩
    rintro x hx y hy same
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    simpa [setAt] using congrFun same a

/-- The codomain assignment is observed only on the supplied edge set. -/
theorem rank_bound (l : List A) (nd : l.Nodup) (r : List B) (enc : (A→Bool)→B→Bool)
    (inj : ∀f,Supported l f→∀h,Supported l h→(∀y∈r,enc f y=enc h y)→f=h) :
    l.length≤r.length := by
  classical
  let code := fun f y => if y∈r then enc f y else false
  have inject (f) (hf : f∈assignments l) (h) (hh : h∈assignments l) (eq : code f=code h) : f=h :=
    inj f ((mem_assignments _ _).mp hf) h ((mem_assignments _ _).mp hh)
      (fun y hy => by simpa [code,hy] using congrFun eq y)
  have sub : (assignments l).map code ⊆ assignments r := by
    intro z hz; obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
    exact (mem_assignments _ _).mpr (fun y hy => ite_eq_right (fun h => False.elim (hy h)))
  have count := (nodup_map_on _ (nodup_assignments _ nd) _ inject).length_le_of_subset sub
  rw [List.length_map,length_assignments,length_assignments] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp count

end WellNestedWordProblem.SurfaceMCFG.Families
