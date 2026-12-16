import WellNestedWordProblem.MalnormalSpecialQuotients.NativeRepresentativeChartAssembly
import WellNestedWordProblem.MalnormalSpecialQuotients.InducedSubdividedWallDual
import WellNestedWordProblem.MalnormalSpecialQuotients.SubdivisionVertexOrbitRepresentatives

/-! The two first halves of the original edge and its reverse
give the two geometric edge orbits of the subdivision. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V T W S : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {ev : T → G}
variable (tree : X.IsTree) (o : V) [Fact (WNPlane.TreeAction.Preserves G X)]
local notation "moves" => (Fact.out : WNPlane.TreeAction.Preserves G X)
local instance instMulActionNode_wNMSQTNativeHalfEdgeAssembly : MulAction G (Node tree o) := action tree o moves
local notation "Y" => (graph tree o)

def halfEdgeRepresentative (e : X.Dart) : Bool → (Y).Dart
  | false => firstHalfDart tree o e
  | true => firstHalfDart tree o e.symm

private theorem reverse_cross {A : Type} [MulAction G A] {a b x y : A}
    (h : Cross G a b x y) : Cross G x y a b := by
  obtain ⟨g,⟨l,r⟩|⟨l,r⟩⟩ := h
  · exact ⟨g⁻¹,.inl ⟨inv_smul_eq_iff.mpr l.symm,inv_smul_eq_iff.mpr r.symm⟩⟩
  · exact ⟨g⁻¹,.inr ⟨inv_smul_eq_iff.mpr r.symm,inv_smul_eq_iff.mpr l.symm⟩⟩

private theorem compare_cross {A : Type} [MulAction G A] {a b c d x y : A}
    (left : Cross G a b x y) (right : Cross G c d x y) : Cross G a b c d := by
  obtain ⟨g,l|l⟩ := left <;> obtain ⟨h,r|r⟩ := reverse_cross right
  · exact ⟨h*g,.inl ⟨by rw [mul_smul,l.1,r.1],by rw [mul_smul,l.2,r.2]⟩⟩
  · exact ⟨h*g,.inr ⟨by rw [mul_smul,l.1,r.1],by rw [mul_smul,l.2,r.2]⟩⟩
  · exact ⟨h*g,.inr ⟨by rw [mul_smul,l.1,r.2],by rw [mul_smul,l.2,r.1]⟩⟩
  · exact ⟨h*g,.inl ⟨by rw [mul_smul,l.1,r.2],by rw [mul_smul,l.2,r.1]⟩⟩

theorem half_edge_representatives_distinct (safe : WithoutInversions G X) (e : X.Dart)
    (i j : Bool) (v w : Node tree o)
    (left : Cross G (halfEdgeRepresentative tree o e i).fst (halfEdgeRepresentative tree o e i).snd v w)
    (right : Cross G (halfEdgeRepresentative tree o e j).fst (halfEdgeRepresentative tree o e j).snd v w) :
    i=j := by
  cases i <;> cases j
  · rfl
  · have cross := compare_cross left right
    exact (opposite_half_orbits_disjoint tree o moves safe e 1 (by simpa only [one_smul,halfEdgeRepresentative] using cross)).elim
  · have cross := compare_cross right left
    exact (opposite_half_orbits_disjoint tree o moves safe e 1 (by simpa only [one_smul,halfEdgeRepresentative] using cross)).elim
  · rfl

theorem half_edge_representatives_cover (e : X.Dart) (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    {a b : Node tree o} (edge : (Y).Adj a b) :
    ∃ i : Bool, Cross G (halfEdgeRepresentative tree o e i).fst (halfEdgeRepresentative tree o e i).snd a b := by
  let d : (Y).Dart := ⟨(a,b),edge⟩
  obtain ⟨f,listed,g,read⟩ := subdivision_darts_have_four_representatives tree o moves e one d
  have h1 : g • f.fst = a := (congrArg (fun k : (Y).Dart=>k.fst) read).symm
  have h2 : g • f.snd = b := (congrArg (fun k : (Y).Dart=>k.snd) read).symm
  simp only [halfDartRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl
  · exact ⟨false,g,.inl ⟨h1,h2⟩⟩
  · exact ⟨true,g,.inl ⟨h1,h2⟩⟩
  · exact ⟨false,g,.inr ⟨h2,h1⟩⟩
  · exact ⟨true,g,.inr ⟨h2,h1⟩⟩

set_option maxHeartbeats 1600000 in
theorem proper_dual_of_native_half_edge_ports
    [Finite (Orbit G (Node tree o))]
    (safe : WithoutInversions G X)
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (e : X.Dart) (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    (Q : ℕ) (edgeQC : IsQuasiconvex m (edgeGroup G e.fst e.snd) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (r : Orbit G (Node tree o) → Node tree o) (atOrbit : ∀ i, vertexClass G (r i)=i)
    (data : ∀ i, AmbientLocalWallChart m (MulAction.stabilizer G (r i)))
    (left right : Bool → Orbit G (Node tree o)) (sign : W → S → Bool) (inhabited : Nonempty S)
    (wallAction : ∀ i, MulAction (edgeGroup G (halfEdgeRepresentative tree o e i).fst (halfEdgeRepresentative tree o e i).snd) W)
    (siteAction : ∀ i, MulAction (edgeGroup G (halfEdgeRepresentative tree o e i).fst (halfEdgeRepresentative tree o e i).snd) S)
    (L : ∀ i, letI := wallAction i; letI := siteAction i
      NativeRepresentativePort r data sign (left i)
        (edgeGroup G (halfEdgeRepresentative tree o e i).fst (halfEdgeRepresentative tree o e i).snd).subtype
        (halfEdgeRepresentative tree o e i).fst)
    (R : ∀ i, letI := wallAction i; letI := siteAction i
      NativeRepresentativePort r data sign (right i)
        (edgeGroup G (halfEdgeRepresentative tree o e i).fst (halfEdgeRepresentative tree o e i).snd).subtype
        (halfEdgeRepresentative tree o e i).snd) :
    ∃ seeds : List (Set G), ∃ _ : Discrete seeds,
      Nonempty (LocalFamily seeds) ∧ (∀ c : Finset (Orientation seeds),Good c → Finite (stabilizer c)) ∧
        ∀ d : (Y).Dart,transverseTrace (fun g : G=>g • (Sum.inl e.fst : Node tree o)) d∈orbits seeds := by
  let D := shiftTwistedChart m C hyp r atOrbit data
  let w (i : Orbit G (Node tree o)) := (D i).W
  let x (i : Orbit G (Node tree o)) := (D i).U
  let _ (i : Orbit G (Node tree o)) : MulAction (MulAction.stabilizer G i.out) (w i) := (D i).wallAction
  let _ (i : Orbit G (Node tree o)) : MulAction (MulAction.stabilizer G i.out) (x i) := (D i).siteAction
  let side (i : Orbit G (Node tree o)) := (D i).side
  apply proper_dual_from_induced_subdivision_models tree o (W:=w) (P:=x) side safe
    (subdivision_without_inversions tree o moves) m C hyp e one Q edgeQC almost
    (fun i=>(D i).natural) (fun i=>(D i).wallBank) (fun i=>(D i).stabilizers)
    (fun i=>(D i).inhabited) (fun i=>(D i).finite) (fun i=>(D i).proper)
    (halfEdgeRepresentative tree o e) ?_ (half_edge_representatives_distinct tree o safe e)
    (half_edge_representatives_cover tree o e one) (.inl e.fst)
  intro i
  let _ := wallAction i
  let _ := siteAction i
  exact edgePortDatumFromRepresentativePorts side (fun j=>(D j).natural) sign _ _
    (wallAction i) (siteAction i) inhabited
    ((L i).atQuotientRepresentative C hyp atOrbit) ((R i).atQuotientRepresentative C hyp atOrbit)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.proper_dual_of_native_half_edge_ports
