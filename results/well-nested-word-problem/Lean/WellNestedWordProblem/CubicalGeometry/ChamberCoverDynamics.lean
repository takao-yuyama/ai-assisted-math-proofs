import WellNestedWordProblem.CubicalGeometry.RegularChamberRefinement
import WellNestedWordProblem.CubicalGeometry.DoubleChamberSheets

/-! Regular covers of chamber orbits refine a sheet matching
without changing its old edge geometry. The additional sheet
factor is constant along each lifted edge. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {V U R : Type} {B : Graded V}

def fiberPermutation (perm : Equiv.Perm U) (next : U→Equiv.Perm R) : Equiv.Perm (U×R) where
  toFun p := (perm p.1,next p.1 p.2)
  invFun p := (perm.symm p.1,(next (perm.symm p.1)).symm p.2)
  left_inv p := by
    change (perm.symm (perm p.1),(next (perm.symm (perm p.1))).symm (next p.1 p.2))=p
    rw [perm.symm_apply_apply,(next p.1).symm_apply_apply]
  right_inv p := by
    change (perm (perm.symm p.1),next (perm.symm p.1) ((next (perm.symm p.1)).symm p.2))=p
    rw [perm.apply_symm_apply,(next (perm.symm p.1)).apply_symm_apply]

variable {Q : Type} [Group Q] [MulAction Q V]

theorem fiber_permutations_for_chamber_cover [Finite U]
    (P : PartialChamberSheets B U) (ρ : Q→V→Equiv.Perm U)
    (one : ∀ v,ρ 1 v=1) (mul : ∀ (g h : Q) (v : V),ρ (g*h) v=ρ g (h • v)*ρ h v)
    (natural : ∀ (g : Q) {x y : V×U},P.liftedEdge x y →
      P.liftedEdge (g • x.1,ρ g x.1 x.2) (g • y.1,ρ g y.1 y.2))
    (bank : HasOrbitBank (⊤ : Subgroup Q) (Set.univ : Set V)) :
    letI := sheetSiteAction ρ one mul
    letI := sheetRegionAction P.liftedEdge (fun g {_ _}=>natural g)
    ∀ K : ∀ i : Orbit Q (SheetRegions P.liftedEdge),FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out),
    ∃ d : ℕ,0<d ∧ ∃ act : Q→V→Equiv.Perm (U×Fin d),
      (∀ v,act 1 v=1) ∧ (∀ (g h : Q) (v : V),act (g*h) v=act g (h • v)*act h v) ∧
      (∀ g v s,(act g v s).1=ρ g v s.1) ∧
      (∀ (g : Q) {x y : V×(U×Fin d)},(P.withConstantFactor (Fin d)).liftedEdge x y →
        (P.withConstantFactor (Fin d)).liftedEdge (g • x.1,act g x.1 x.2) (g • y.1,act g y.1 y.2)) ∧
      ∀ g (v : V) (s : U) (t : Fin d),(act g v (s,t)).2=t ↔
        vertexCocycle Q g (sheetRegion P.liftedEdge (v,s))∈
          (K (vertexClass Q (sheetRegion P.liftedEdge (v,s)))).toSubgroup := by
  let _ := sheetSiteAction ρ one mul
  let _ := sheetRegionAction P.liftedEdge (fun g {_ _}=>natural g)
  intro K
  have ambient := sheet_site_orbit_bank ρ one mul bank
  obtain ⟨d,hd,extra,first,second,constant,kernel⟩ :=
    regular_chamber_refinement P.liftedEdge (fun g {_ _}=>natural g) (fun {_ _}=>P.lifted_edge_symm) ambient K
  let act (g : Q) (v : V) := fiberPermutation (ρ g v) (fun s=>extra g (v,s))
  refine ⟨d,hd,act,?_,?_,fun _ _ _=>rfl,?_,?_⟩
  · intro v
    apply Equiv.ext
    intro p
    change (ρ 1 v p.1,extra 1 (v,p.1) p.2)=p
    rw [one,first]
    rfl
  · intro g h v
    apply Equiv.ext
    intro p
    change (ρ (g*h) v p.1,extra (g*h) (v,p.1) p.2)=
      (ρ g (h • v) (ρ h v p.1),extra g (h • v,ρ h v p.1) (extra h (v,p.1) p.2))
    rw [mul,second]
    rfl
  · intro g x y edge
    have old : P.liftedEdge (x.1,x.2.1) (y.1,y.2.1) := ⟨edge.1,edge.2.1⟩
    have shift := natural g old
    refine ⟨shift.1,shift.2,?_⟩
    change extra g (x.1,x.2.1) x.2.2=extra g (y.1,y.2.1) y.2.2
    rw [constant g _ _ old,edge.2.2]
  · exact fun g v s t=>kernel g (v,s) t

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.fiber_permutations_for_chamber_cover
