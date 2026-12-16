import WellNestedWordProblem.MalnormalSpecialQuotients.LocalWallCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WellNestedWordProblem.CubicalGeometry.StabilizerQuasiconvex

/-! Changing the vertex representative conjugates the native
stabilizer action. The proof records quasiconvexity in the
ambient marking, so it needs no separately transported marking. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T : Type} [GroupLaw G] {ev : T → G} (m : Marking ev)

structure AmbientLocalWallChart (H : Subgroup G) where
  W : Type
  U : Type
  wallAction : MulAction H W
  siteAction : MulAction H U
  side : W → U → Bool
  natural : letI := wallAction; letI := siteAction
    ∀ (h : H) w x, side (h • w) (h • x) = side w x
  wallBank : letI := wallAction
    HasOrbitBank (⊤ : Subgroup H) (Set.univ : Set W)
  stabilizers : letI := wallAction
    ∀ (w : W), ∃ R, IsQuasiconvex m ((MulAction.stabilizer H w).map H.subtype) R
  inhabited : Nonempty U
  finite : ∀ x y, (physicalSeparators side x y).Finite
  proper : letI := siteAction
    ∀ x r, {h : H | (physicalSeparators side x (h • x)).ncard ≤ r}.Finite

variable {H : Subgroup G} (A : AmbientLocalWallChart m H)

def conjugateSubgroupEquiv (g : G) :
    H ≃* H.map (MulAut.conj g).toMonoidHom :=
  H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective

def AmbientLocalWallChart.conjugatedTo (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) (g : G)
    {Q : Subgroup G} (e : H ≃* Q) (reads : ∀ h : H, (e h).val = MulAut.conj g h.val) :
    AmbientLocalWallChart m Q := by
  let independentWall := A.wallAction
  let independentSite := A.siteAction
  let wall : MulAction Q A.W := by
    letI := independentWall
    exact MulAction.compHom A.W e.symm.toMonoidHom
  let site : MulAction Q A.U := by
    letI := independentSite
    exact MulAction.compHom A.U e.symm.toMonoidHom
  have wallRead (h : H) (w : A.W) : wall.smul (e h) w = independentWall.smul h w := by
    change independentWall.smul (e.symm (e h)) w = independentWall.smul h w
    rw [e.symm_apply_apply]
  refine {
    W := A.W, U := A.U, wallAction := wall, siteAction := site, side := A.side
    natural := fun h w x => A.natural (e.symm h) w x
    wallBank := ?_, stabilizers := ?_, inhabited := A.inhabited, finite := A.finite, proper := ?_ }
  · let _ := independentWall
    obtain ⟨I, finite, r, all⟩ := A.wallBank
    let _ := wall
    refine ⟨I, finite, r, Set.Subset.antisymm (Set.subset_univ _) ?_⟩
    intro w _
    obtain ⟨i,h,read⟩ := all.symm ▸ Set.mem_univ w
    exact ⟨i,⟨e h.val,Subgroup.mem_top _⟩,(wallRead h.val (r i)).trans read⟩
  · let _ := independentWall
    intro w
    obtain ⟨R, hR⟩ := A.stabilizers w
    have read : (@MulAction.stabilizer Q A.W _ wall w).map Q.subtype =
        ((MulAction.stabilizer H w).map H.subtype).map (MulAut.conj g).toMonoidHom := by
      ext z
      constructor
      · rintro ⟨h, hh, rfl⟩
        obtain ⟨h,rfl⟩ := e.surjective h
        exact ⟨h.val,⟨h,(wallRead h w).symm.trans hh,rfl⟩,(reads h).symm⟩
      · rintro ⟨_,⟨h,hh,rfl⟩,rfl⟩
        exact ⟨e h,(wallRead h w).trans hh,reads h⟩
    rw [read]
    exact conjugate_convex m C hyp _ g hR
  · intro x r
    exact (A.proper x r).preimage e.symm.injective.injOn

def AmbientLocalWallChart.conjugated (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) (g : G) :
    AmbientLocalWallChart m (H.map (MulAut.conj g).toMonoidHom) :=
  A.conjugatedTo m C hyp g (conjugateSubgroupEquiv g) (fun _=>rfl)

variable {V : Type} [MulAction G V]

def stabilizerConjugation {a b : V} (g : G) (atB : g • a = b) :
    MulAction.stabilizer G a ≃* MulAction.stabilizer G b :=
  let e := (MulAction.stabilizer_smul_eq_stabilizer_map_conj g a)
  (conjugateSubgroupEquiv g).trans (MulEquiv.subgroupCongr ((congrArg (MulAction.stabilizer G) atB).symm.trans e).symm)

theorem stabilizer_conjugation_reads {a b : V} (g : G) (atB : g • a=b)
    (h : MulAction.stabilizer G a) :
    (stabilizerConjugation g atB h).val=MulAut.conj g h.val := rfl

theorem ambient_local_chart_at_translated_vertex
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) {a b : V} (g : G) (read : g • a = b)
    (data : AmbientLocalWallChart m (MulAction.stabilizer G a)) :
    Nonempty (AmbientLocalWallChart m (MulAction.stabilizer G b)) := by
  have e := MulAction.stabilizer_smul_eq_stabilizer_map_conj g a
  rw [read] at e
  exact ⟨e.symm ▸ data.conjugated m C hyp g⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.AmbientLocalWallChart.conjugated
