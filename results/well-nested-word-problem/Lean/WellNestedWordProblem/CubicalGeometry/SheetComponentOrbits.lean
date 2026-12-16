import WellNestedWordProblem.CubicalGeometry.PartialSheetDevelopments
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! A finite set of sheets over each vertex gives finitely many
orbits of lifted sites. Any invariant graph of lifted sites
gives cocompact actions on the connected components. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation WellNestedWordProblem.MalnormalSpecialQuotients
open scoped Pointwise
noncomputable section

variable {A V U : Type} [Group A] [MulAction A V]
variable (perm : A→V→Equiv.Perm U) (one : ∀ v,perm 1 v=1)
variable (mul : ∀ g h v,perm (g*h) v=perm g (h • v)*perm h v)

@[instance_reducible] def sheetSiteAction : MulAction A (V×U) where
  smul g x := (g • x.1,perm g x.1 x.2)
  one_smul x := Prod.ext (one_smul A x.1) (by
    change perm 1 x.1 x.2=x.2
    simp only [one,Equiv.Perm.one_apply])
  mul_smul g h x := Prod.ext (mul_smul g h x.1) (by
    change perm (g*h) x.1 x.2=perm g (h • x.1) (perm h x.1 x.2)
    rw [mul]
    rfl)

theorem sheet_site_orbit_bank [Finite U] (bank : HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set V)) :
    letI := sheetSiteAction perm one mul
    HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set (V×U)) := by
  let _ := sheetSiteAction perm one mul
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  refine ⟨I×U,inferInstance,fun p=>(u p.1,p.2),?_⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,g,first⟩ := read.symm ▸ (Set.mem_univ x.1)
  refine ⟨(i,(perm g.val (u i)).symm x.2),g,Prod.ext first ?_⟩
  exact Equiv.apply_symm_apply _ _

variable {X : Type} [MulAction A X]
variable (r : X→X→Prop)

def reachedSites (p : X) : Set X := {x | ReflTransGen r p x}

theorem reached_sites_eq_of_reach (reverse : ∀ {x y},r x y → r y x) {p q : X}
    (path : ReflTransGen r p q) : reachedSites r p=reachedSites r q := by
  have back : ReflTransGen r q p := by
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact (ReflTransGen.single (reverse edge)).trans ih
  exact Set.ext (fun _=>⟨fun f=>back.trans f,fun f=>path.trans f⟩)

theorem reached_path_move (natural : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (g : A) {p q : X} (path : ReflTransGen r p q) : ReflTransGen r (g • p) (g • q) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (natural g edge)

theorem reached_sites_move (natural : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (g : A) (p : X) : reachedSites r (g • p)=g • reachedSites r p := by
  ext x
  constructor
  · intro path
    refine ⟨g⁻¹ • x,?_,smul_inv_smul g x⟩
    have toward := reached_path_move r (fun h {_ _}=>natural h) g⁻¹ path
    rw [inv_smul_smul] at toward
    exact toward
  · rintro ⟨y,path,rfl⟩
    exact reached_path_move r (fun h {_ _}=>natural h) g path

theorem reached_sites_has_stabilizer_orbit_bank
    (bank : HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set X))
    (natural : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (reverse : ∀ {x y},r x y → r y x) (p : X) :
    HasOrbitBank (MulAction.stabilizer A (reachedSites r p)) (reachedSites r p) := by
  rw [←top_inf_eq (MulAction.stabilizer A (reachedSites r p))]
  refine orbit_bank_of_connected_region bank (Set.subset_univ _) ?_
  intro g _ x hx atMove
  have here : ReflTransGen r p x := hx
  have moved : ReflTransGen r (g • p) (g • x) := reached_path_move r (fun h {_ _}=>natural h) g here
  rw [←reached_sites_move r (fun g {_ _} => natural g),reached_sites_eq_of_reach r reverse moved,
    ←reached_sites_eq_of_reach r reverse atMove]

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.sheet_site_orbit_bank
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.reached_sites_has_stabilizer_orbit_bank
