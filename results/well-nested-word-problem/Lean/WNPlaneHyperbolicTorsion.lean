import WNGeometryOrdinaryHyperbolicity
import WNBoundedFiniteAction
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Data.Finset.Max

/-! The midpoint of a diameter of a finite subgroup orbit has uniformly
small displacement under the entire subgroup. This is a consequence
of the ordinary four-point inequality, with an explicit integer radius. -/
namespace WNPlane.HyperbolicTorsion
open WellNestedWordProblem.Geometry TriangleCore
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem finite_orbit_diameter_center (D:Distance G) (geo:TriangleCore.Geodesic D) (C:ℕ) (hyp:Rips.FourPoint D C)
    (left:∀g x y:G,D.d (g*x) (g*y)=D.d x y) (H:Subgroup G) [Finite H] :
    ∃(m:G) (p:TriangleCore.Arc D) (i:ℕ),p.first∈H ∧ p.last∈H ∧ i≤p.n ∧ m=p.v i ∧ ∀h∈H,D.d m (h*m)≤2*C+1 := by
  classical
  let _ := Fintype.ofFinite H
  let gap (p:H×H) := D.d p.1.val p.2.val
  obtain ⟨⟨p,q⟩,_,top⟩ := Finset.exists_max_image (Finset.univ:Finset (H×H)) gap Finset.univ_nonempty
  let L := D.d p.val q.val
  have diam (x y:H) : D.d x.val y.val≤L := top (x,y) (Finset.mem_univ _)
  obtain ⟨path,first,last,len⟩ := geo p q
  let m := path.v (L/2)
  have short : L/2≤path.n := by rw [len]; exact Nat.div_le_self _ _
  have dl : D.d m p.val=L/2 := by rw [D.symm,←first]; exact path.from_first _ short
  have dr : D.d m q.val=L-L/2 := by rw [←last]; exact (path.to_last _ short).trans (congrArg (·-L/2) len)
  have radius (x:H) : D.d m x.val≤L-L/2+C := by
    have b := hyp m x.val p.val q.val
    rw [dl,dr] at b
    have b1 := diam x q
    have b2 := diam p x
    change D.d m x.val+L≤_ at b
    omega
  refine ⟨m,path,L/2,first ▸ p.property,last ▸ q.property,short,rfl,fun g hg => ?_⟩
  let h:H := ⟨g,hg⟩
  have shift (s:H) : D.d (g*m) s.val≤L-L/2+C := by
    have e := left g m ((h⁻¹*s:H):G)
    change D.d (g*m) (g*(g⁻¹*s.val))=_ at e
    rw [mul_inv_cancel_left] at e
    rw [e]; exact radius _
  have chk := hyp m (g*m) p.val q.val
  rw [dl,dr,D.symm p.val (g*m)] at chk
  have b1 := shift p
  have b2 := shift q
  change D.d m (g*m)+L≤_ at chk
  omega

theorem finite_orbit_center (D:Distance G) (geo:TriangleCore.Geodesic D) (C:ℕ) (hyp:Rips.FourPoint D C)
    (left:∀g x y:G,D.d (g*x) (g*y)=D.d x y) (H:Subgroup G) [Finite H] :
    ∃m:G,∀h∈H,D.d m (h*m)≤2*C+1 := by
  obtain ⟨m,_,_,_,_,_,_,small⟩:=finite_orbit_diameter_center D geo C hyp left H
  exact ⟨m,small⟩

noncomputable def ball (m:Marking ev) (R:ℕ) : Finset G := by
  classical
  exact ((MullerSchupp.CenterGeometry.ballWords m.letters R).map (read ev)).toFinset

theorem ball_mem (m:Marking ev) (R:ℕ) {g:G} (small:m.norm.len g≤R) : g∈ball m R := by
  classical
  obtain ⟨w,rfl,len⟩ := m.shortest g
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,MullerSchupp.CenterGeometry.ball_contains m.letters m.all _ (len.trans_le small),rfl⟩)

theorem conjugate_into_ball (m:Marking ev) {C:ℕ} (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) [Finite H] : ∃g:G,∀h∈H,g⁻¹*h*g∈ball m (2*C+1) := by
  obtain ⟨g,small⟩ := finite_orbit_center (wordDistance m) (OrdinaryHyperbolicity.geodesic m) C hyp
    (MullerSchupp.CenterGeometry.dist_translate m.norm) H
  exact ⟨g,fun h hh => ball_mem m _ (by
    have b := small h hh
    change m.norm.len (g⁻¹*(h*g))≤_ at b
    simpa only [mul_assoc] using b)⟩

theorem bounded (m:Marking ev) {C:ℕ} (hyp:Rips.FourPoint (wordDistance m) C) :
    VirtualCentralizer.BoundedFiniteSubgroups G := by
  classical
  let B := ball m (2*C+1)
  refine ⟨B.card,fun H hH => ?_⟩
  obtain ⟨g,into⟩ := conjugate_into_ball m hyp H
  let f (h:H) : B := ⟨g⁻¹*h.val*g,into h.val h.property⟩
  have inj : Function.Injective f := fun x y e => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f inj

theorem finite_action (m:Marking ev) {C:ℕ} (hyp:Rips.FourPoint (wordDistance m) C) :
    VirtualCentralizer.FiniteAction G := VirtualCentralizer.finite_action_of_bounded (bounded m hyp)

#print axioms conjugate_into_ball
#print axioms finite_action
end WNPlane.HyperbolicTorsion
