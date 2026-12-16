import WellNestedWordProblem.MalnormalSpecialQuotients.AmbientVertexCutExtensions
import WellNestedWordProblem.MalnormalSpecialQuotients.IndexedWallOrbitModels

/-! The full edge and its two adjacent vertex groups share a
proper system of indexed wall traces. Each incident extension
comes with a cocompact support and a quasiconvex stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {H L R I T U J : Type} [GroupLaw H] [GroupLaw L] [GroupLaw R]
variable {evH : T→H} {evL : U→L} {evR : J→R}

@[instance_reducible] def groupPointAction (G : Type) [Group G] : MulAction G G where
  smul := (· * ·)
  one_smul := one_mul
  mul_smul := mul_assoc

structure MarkedCutBank {G V : Type} [GroupLaw G] {ev : V→G} (m : Marking ev) (I : Type) where
  stabilizing : I→Subgroup G
  sign : I→G→Bool
  support : I→Set G
  quasiconvex : ∀ i,∃ R,IsQuasiconvex m (stabilizing i) R
  bank : letI := groupPointAction G; ∀ i,HasOrbitBank (stabilizing i) (support i)
  stable : ∀ i g,g∈stabilizing i → ∀ x,sign i (g*x)=sign i x
  constant : ∀ i x y,(wordDistance m).d x y≤1 → x∉support i → y∉support i → sign i x=sign i y

theorem MarkedCutBank.locally_finite {G V : Type} [GroupLaw G] {ev : V→G} {m : Marking ev} [Finite I]
    (walls : MarkedCutBank m I) (x y : G) :
    letI := groupPointAction G
    (physicalSeparators (cosetWallSide walls.stabilizing walls.sign walls.stable) x y).Finite := by
  let _ := groupPointAction G
  have free (u : G) : Finite (MulAction.stabilizer G u) := by
    apply Finite.of_injective (fun (_ : MulAction.stabilizer G u)=>PUnit.unit)
    intro a b _
    have aa : a.val*u=u := a.property
    have bb : b.val*u=u := b.property
    exact Subtype.ext (mul_right_cancel (aa.trans bb.symm))
  exact coset_wall_separators_finite walls.stabilizing walls.sign walls.stable
    (OrdinaryHyperbolicity.geodesic m) (MullerSchupp.CenterGeometry.dist_translate m.norm) free
    walls.support walls.bank walls.constant x y

variable (E₀ : Subgroup H) {B : Type} {gen : B→E₀}

set_option maxHeartbeats 2200000 in
theorem common_edge_cut_bank_extends_to_both_vertices
    [E₀.FiniteIndex] (mH : Marking evH)
    (n : letI := WNPlane.projectLaw E₀; Marking gen) (C₀ : ℕ)
    (hyp₀ : letI := WNPlane.projectLaw E₀; Rips.FourPoint (wordDistance n) C₀)
    (A : I→Subgroup E₀) (side : I→E₀→Bool)
    (qc : letI := WNPlane.projectLaw E₀; ∀ i,∃ Q,SetConvex (wordDistance n) (A i : Set E₀) Q)
    (apart : letI := WNPlane.projectLaw E₀; ∀ i,∃ D,∀ x y,(wordDistance n).d x y≤1 →
      ¬Walls.NearSet (wordDistance n) D x (A i : Set E₀) →
      ¬Walls.NearSet (wordDistance n) D y (A i : Set E₀) → side i x=side i y)
    (stable : ∀ i g,g∈A i → ∀ x,side i (g*x)=side i x)
    (mL : Marking evL) (CL : ℕ) (hypL : Rips.FourPoint (wordDistance mL) CL)
    (f : H→*L) (injL : Function.Injective f)
    (nearL : ∃ Q,IsQuasiconvex mL (E₀.map f) Q)
    (P : Subgroup L) [P.FiniteIndex] (modelL : FiniteSpecialModel P) (traceL : P.comap f=E₀)
    (mR : Marking evR) (CR : ℕ) (hypR : Rips.FourPoint (wordDistance mR) CR)
    (g : H→*R) (injR : Function.Injective g)
    (nearR : ∃ Q,IsQuasiconvex mR (E₀.map g) Q)
    (Q : Subgroup R) [Q.FiniteIndex] (modelR : FiniteSpecialModel Q) (traceR : Q.comap g=E₀) :
    ∃ (read : H→E₀) (left : MarkedCutBank mL I) (right : MarkedCutBank mR I),
      (∀ x : E₀,read x.val=x) ∧ (∀ (h : E₀) x,read (h.val*x)=h*read x) ∧
      (∀ i,(left.stabilizing i).comap f=(A i).map E₀.subtype) ∧
      (∀ i,(right.stabilizing i).comap g=(A i).map E₀.subtype) ∧
      (∀ i h,left.sign i (f h)=side i (read h)) ∧
      (∀ i h,right.sign i (g h)=side i (read h)) := by
  classical
  let _ := WNPlane.projectLaw E₀
  let _ := finiteIndexLeftAction E₀
  let _ : Group E₀ := E₀.toGroup
  let _ := groupPointAction L
  let _ := groupPointAction R
  obtain ⟨coords⟩ := finite_index_word_coordinates E₀ mH n
  let read := coords.read
  have exactRead (x : E₀) : read x.val=x := by
    have eq : x • (1 : H)=x.val := mul_one _
    exact eq ▸ coords.onBaseOrbit x
  have move (h : E₀) (x : H) : read (h.val*x)=h*read x := coords.equivariant h x
  have unit : read 1=1 := exactRead 1
  choose q convex using qc
  choose r constant using apart
  have left (i : I) := ArtinWall.quasiconvex_cut_extends_to_ambient_vertex P f E₀ traceL modelL
    mL CL hypL injL nearL n C₀ hyp₀ read move unit (A i) (q i) (r i) (convex i) (side i) (constant i) (stable i)
  have right (i : I) := ArtinWall.quasiconvex_cut_extends_to_ambient_vertex Q g E₀ traceR modelR
    mR CR hypR injR nearR n C₀ hyp₀ read move unit (A i) (q i) (r i) (convex i) (side i) (constant i) (stable i)
  choose AL cutL supportL lTrace lReads lQC lBank lStable lConstant using left
  choose AR cutR supportR rTrace rReads rQC rBank rStable rConstant using right
  exact ⟨read,⟨AL,cutL,supportL,lQC,lBank,lStable,lConstant⟩,
    ⟨AR,cutR,supportR,rQC,rBank,rStable,rConstant⟩,exactRead,move,lTrace,rTrace,lReads,rReads⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.common_edge_cut_bank_extends_to_both_vertices
