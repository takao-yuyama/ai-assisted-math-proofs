import WellNestedWordProblem.MalnormalSpecialQuotients.BasedWallAuxiliaryModel

/-! Distinct fine elevations of one coarse boundary have narrow
common walls when the corresponding based auxiliary models have
connected intersections. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTSameFibreWallNearness : MulAction (loops X o) (sites X o) := Development.deck X o

theorem same_coarse_common_action_walls_near
    (J : Subgroup (Artin E)) [J.FiniteIndex]
    (N : Subgroup (loops X o)) (R : ℕ) (A : Set (sites X o))
    (below : J.comap (loops X o).subtype≤N)
    (keep : MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype)
    (safe : ∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*R+1 → g • A=A)
    (g : loops X o) (member : g∈N)
    (distinct : ∀ k∈J.comap (loops X o).subtype, (k*g) • A≠A)
    (b : sites X o) (hb : b∈A) {a₁ a₂ : L}
    (d₁ v₁ : DevelopedEdge X o a₁) (d₂ v₂ : DevelopedEdge X o a₂)
    (B₁ : BasedWallAuxiliary X o A d₁ N R) (B₂ : BasedWallAuxiliary X o A d₂ N R)
    (other₁ : v₁.initial∈g • A) (other₂ : v₂.initial∈g • A)
    (shared₁ : d₁.actionWall (cosetSheetBase J)=v₁.actionWall (cosetSheetBase J))
    (shared₂ : d₂.actionWall (cosetSheetBase J)=v₂.actionWall (cosetSheetBase J)) :
    let K := J.comap (loops X o).subtype
    letI := MulAction.compHom (sites X o) K.subtype
    let z := vertex (V := sites X o) K
    (((developedGraph X o).map z).induce (z '' B₁.hull∩z '' B₂.hull)).Preconnected →
    ∃ (u₁ : DevelopedEdge X o a₁) (u₂ : DevelopedEdge X o a₂),
      u₁.actionWall (cosetSheetBase J)=d₁.actionWall (cosetSheetBase J) ∧
      u₂.actionWall (cosetSheetBase J)=d₂.actionWall (cosetSheetBase J) ∧
      (metric X o).d u₁.initial u₂.initial≤2*R := by
  let K := J.comap (loops X o).subtype
  let _ := MulAction.compHom (sites X o) K.subtype
  let z := vertex (V := sites X o) K
  let Q := z '' B₁.hull∩z '' B₂.hull
  let D := metric X o
  change (((developedGraph X o).map z).induce Q).Preconnected → _
  intro connected
  have translated : z (g • b)∈z '' (g • A) := ⟨g • b,Set.smul_mem_smul_set hb,rfl⟩
  let start : Q := ⟨z b,⟨b,B₁.base_inside hb,rfl⟩,⟨b,B₂.base_inside hb,rfl⟩⟩
  let finish : Q := ⟨z (g • b),
    (auxiliary_model_contains_contacting_elevation X o J N R A d₁ v₁ B₁ below g member other₁ shared₁) translated,
    (auxiliary_model_contains_contacting_elevation X o J N R A d₂ v₂ B₂ below g member other₂ shared₂) translated⟩
  have outside : finish.val∉z '' Superconvex.neighborhood D A R := by
    rintro ⟨x,⟨p,hp,near⟩,read⟩
    change z x=z (g • b) at read
    obtain ⟨k,move⟩ := Quotient.exact read
    change k.val • (g • b)=x at move
    have eq : (k.val*g) • b=x := (mul_smul ..).trans move
    have distance : D.d p ((k.val*g) • b)≤2*R+1 := by
      rw [eq,D.symm]
      exact near.trans (by omega)
    exact distinct k.val k.property (safe (k.val*g) (N.mul_mem (below k.property) member) p hp b hb distance)
  have iso (k : K) (x y : sites X o) : D.d (k • x) (k • y)=D.d x y := by
    change size E ((k.val.val*x.val)⁻¹*(k.val.val*y.val))=size E (x.val⁻¹*y.val)
    simp [mul_assoc]
  obtain ⟨x,out,near,h₁,h₂⟩ := quotient_first_exit_in_two_carriers X o iso A B₁.hull B₂.hull R
    start finish (connected start finish) ⟨b,hb,rfl⟩ outside
  obtain ⟨u₁,eq₁,near₁⟩ := first_exit_supplies_edge_of_based_wall X o J N R A d₁ B₁ below keep safe
    x out near h₁
  obtain ⟨u₂,eq₂,near₂⟩ := first_exit_supplies_edge_of_based_wall X o J N R A d₂ B₂ below keep safe
    x out near h₂
  have left : D.d x u₁.initial≤R := near₁
  have right : D.d x u₂.initial≤R := near₂
  refine ⟨u₁,u₂,eq₁.symm,eq₂.symm,?_⟩
  change D.d u₁.initial u₂.initial≤2*R
  have triangle := D.triangle u₁.initial x u₂.initial
  rw [D.symm u₁.initial x] at triangle
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.same_coarse_common_action_walls_near
