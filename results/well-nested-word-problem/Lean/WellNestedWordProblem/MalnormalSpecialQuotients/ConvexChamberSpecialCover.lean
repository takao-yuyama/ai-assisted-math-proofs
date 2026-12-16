import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualWallStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexDualDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WNGeometrySubgroupIntersection

/-! A virtually special chamber stabilizer has a special
finite cover on its actual convex chamber. The comparison
uses the induced wall stabilizers in that chamber. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3600000
noncomputable section

variable {A T : Type} [GroupLaw A] {seeds : List (Set A)} {ev : T → A}
variable (disc : Discrete seeds) (family : LocalFamily seeds)
variable (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer A x))
variable {S : Set (Vertices seeds)} (cv : Convex (regionDistance (principal seeds 1)) S)
variable (H : Subgroup A)
variable (keeps : letI := vertexAction disc; ∀ (h : H) {x : Vertices seeds}, x ∈ S → h.val • x ∈ S)
variable (bank : letI := vertexAction disc; HasOrbitBank H S)
local instance instMulActionOrientedWalls_wNMSQTConvexChamberSpecialCover : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
local notation "D" => (regionDistance (principal seeds 1))

include disc family stabs cv keeps bank in
theorem principal_chamber_intrinsic_wall_products_separable (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (model : VirtualFiniteSpecialModel H) (o : S) :
    ∀ u v : OrientedWalls seeds, SubsetSeparable
      ((MulAction.stabilizer H u : Set H) * (MulAction.stabilizer H v : Set H)) := by
  let _ := vertexAction disc
  let law : GroupLaw H := WNPlane.projectLaw _
  let _ := law
  have stable (g : A) (inside : g∈H) : g • S=S := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact keeps ⟨g,inside⟩ hx
    · intro hv
      exact ⟨g⁻¹ • v,keeps ⟨g⁻¹,H.inv_mem inside⟩ hv,smul_inv_smul g v⟩
  have iso (g : A) (u v : Vertices seeds) : (D).d (g • u) (g • v)=(D).d u v :=
    translated_distance g (u.property.symm.trans v.property)
  have left := MullerSchupp.CenterGeometry.dist_translate m.norm
  obtain ⟨factor,lip⟩ := orbit_lipschitz_of_finite_unit_ball o.val (OrdinaryHyperbolicity.geodesic m)
    iso left (marked_unit_ball_finite m)
  obtain ⟨R,hQC⟩ := convex_cocompact_carrier_group_quasiconvex (V := Vertices seeds) C hyp
    (region_geodesic (principal seeds 1)) S cv o.val o.property H stable bank iso left
    (principal_metric_action_proper disc family stabs o.val) factor lip
  have range : H.subtype.range=H := by
    ext g
    exact ⟨fun ⟨z,eq⟩=>eq ▸ z.property,fun h=>⟨⟨g,h⟩,rfl⟩⟩
  have large : IsQuasiconvex m H.subtype.range R := by rwa [range]
  obtain ⟨U,gen,n,J,hypH,transfer⟩ := marked_geometry_of_quasiconvex_embedding m C hyp
    H.subtype H.subtype_injective R large
  have each (w : OrientedWalls seeds) : ∃ Q, SetConvex (wordDistance n) (MulAction.stabilizer H w : Set H) Q := by
    obtain ⟨B,qW⟩ := principal_wall_stabilizers_quasiconvex disc m C hyp family stabs w
    have read : H.subtype '' (MulAction.stabilizer H w : Set H)=
        ↑(H ⊓ MulAction.stabilizer A w : Subgroup A) := by
      ext g
      constructor
      · rintro ⟨h,fix,rfl⟩
        exact ⟨h.property,fix⟩
      · intro mem
        exact ⟨⟨g,mem.1⟩,mem.2,rfl⟩
    exact (transfer _).mpr (read.symm ▸ intersection m H (MulAction.stabilizer A w) hQC qW)
  intro u v
  obtain ⟨B,qU⟩ := each u
  obtain ⟨K,qV⟩ := each v
  let claim (gr : Group H) : Prop :=
    ∀ (U V : @Subgroup H gr), @VirtualFiniteSpecialModel H gr →
      SetConvex (wordDistance n) (U : Set H) B →
      SetConvex (wordDistance n) (V : Set H) K →
      @SubsetSeparable H gr ((U : Set H) * (V : Set H))
  have native : claim (@Electric.Combing.toGroup H law) := by
    intro U V model' nearU nearV
    exact double_product_separable n J hypH
      (quasiconvex_subgroups_separable_in_virtual_special_model n J hypH model') U V nearU nearV
  have sameGroup : @Electric.Combing.toGroup H law=H.toGroup := Group.ext rfl
  exact (Eq.mp (congrArg claim sameGroup) native) _ _ model qU qV

include family stabs cv bank in
theorem principal_chamber_special_contact_cover (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (model : VirtualFiniteSpecialModel H) (o : S)
    (given : FiniteIndexNormalSubgroup H) :
    letI := dualSubsetAction disc H keeps
    ∃ N : FiniteIndexNormalSubgroup H, N.toSubgroup ≤ given.toSubgroup ∧
      ChamberContactCover (S:=S) H N.toSubgroup ∧
      Finite (Orbit N.toSubgroup S) ∧
      (∀ k : N.toSubgroup, k • o=o → k=1) ∧
      Finite (ChamberLabels (S:=S) N.toSubgroup) := by
  let _ := vertexAction disc
  let _ := dualSubsetAction disc H keeps
  have chamberBank := bank
  obtain ⟨I,finite,root,read⟩ := bank
  let _ : Finite I := finite
  let reps (i : I) : S := ⟨root i,by
    rw [←read]
    exact ⟨i,1,one_smul _ _⟩⟩
  have hits (x : S) : ∃ (i : I) (h : H), h • x=reps i := by
    have present : x.val ∈ orbitBank H root :=
      Eq.mp (congrArg (fun W : Set (Vertices seeds) => x.val∈W) read.symm) x.property
    obtain ⟨i,h,eq⟩ := present
    exact ⟨i,h⁻¹,Subtype.ext (by
      change h.val⁻¹ • x.val=root i
      rw [←eq,inv_smul_smul])⟩
  have degree (x : S) : Finite {y : S // chamberAdj x y} := by
    let B := {v : Vertices seeds | (dualGraph seeds).Adj x.val.val v.val}
    let _ : Finite B := (principal_dual_finite_neighbors disc family stabs x.val).to_subtype
    let move (y : {y : S // chamberAdj x y}) : B := ⟨y.val.val,y.property⟩
    exact Finite.of_injective move
      (fun u v eq=>Subtype.ext (Subtype.ext (congrArg (fun w : B => w.val) eq)))
  let _ : Finite (Orbit H S) := by
    apply Finite.of_surjective (fun i : I=>point H (reps i))
    intro v
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
    obtain ⟨i,g,h⟩ := hits x
    exact ⟨i,(congrArg (point H) h).symm.trans (orbit_move g x)⟩
  obtain ⟨K,_,torsionfree⟩ := model_covers model ∅ (by simp)
  obtain ⟨N,below,contacts⟩ := chamber_has_contact_cover disc H keeps reps hits degree
    (given ⊓ K) (principal_chamber_intrinsic_wall_products_separable disc family stabs cv H keeps chamberBank m C hyp model o)
  let _ : N.toSubgroup.FiniteIndex := N.isFiniteIndex'
  have free (h : N.toSubgroup) (fix : h • o=o) : h=1 := by
    let b : MulAction.stabilizer A o.val := ⟨h.val.val,congrArg Subtype.val fix⟩
    let _ := stabs o.val
    have torA : IsOfFinOrder b.val :=
      (MulAction.stabilizer A o.val).subtype.isOfFinOrder (isOfFinOrder_of_finite b)
    have torH : IsOfFinOrder h.val := (isOfFinOrder_iff_pow_eq_one).mpr (by
      obtain ⟨n,pos,eq⟩ := torA.exists_pow_eq_one
      exact ⟨n,pos,Subtype.ext eq⟩)
    exact Subtype.ext (torsionfree _ (below h.property).2 torH)
  exact ⟨N,fun _ h=>(below h).1,contacts,inferInstance,free,
    chamber_wall_labels_finite N.toSubgroup disc keeps degree inferInstance⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.principal_chamber_special_contact_cover
