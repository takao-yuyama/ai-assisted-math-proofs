import WellNestedWordProblem.MalnormalSpecialQuotients.EdgeTransporterOrbitBank
import WellNestedWordProblem.MalnormalSpecialQuotients.TreeWallGroupPieces

/-! A finite bank of edges permits uniform thickening of the
vertex pieces so that every incident transporter coset hits
both pieces. The thickening preserves quasiconvexity. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))
variable (m : Marking ev)

theorem uniform_thickening_hits_incident_transporters (e : X.Dart)
    (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (H : Subgroup G) (S : Set V) (P : V → Set G) (base : V) (baseIn : base∈S)
    (equivariant : ∀ (h : H) (v : V) (x : G),h.val*x∈P (h.val • v) ↔ x∈P v)
    (hasPoints : ∀ v∈S,(P v).Nonempty)
    (edgeBank : letI := treeDartAction (G:=G) moves
      HasOrbitBank H {d : X.Dart | d.fst∈S ∧ d.snd∈S}) :
    ∃ R, 1∈Superconvex.neighborhood (wordDistance m) (P base) R ∧
      ∀ d : X.Dart,d.fst∈S → d.snd∈S →
        (edgeTransporters moves e d∩Superconvex.neighborhood (wordDistance m) (P d.fst) R).Nonempty ∧
        (edgeTransporters moves e d∩Superconvex.neighborhood (wordDistance m) (P d.snd) R).Nonempty := by
  classical
  let _ := treeDartAction (G:=G) moves
  let D := wordDistance m
  have iso (h x y : G) : D.d (h*x) (h*y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm h x y
  obtain ⟨I,finite,r,read⟩ := edgeBank
  let _ : Finite I := finite
  let _ : Fintype I := Fintype.ofFinite I
  have reps (i : I) : (r i).fst∈S ∧ (r i).snd∈S := by
    have h : r i∈orbitBank H r := ⟨i,1,one_smul _ _⟩
    have inside : r i∈{d : X.Dart | d.fst∈S ∧ d.snd∈S} := read ▸ h
    exact inside
  choose a aIn using fun i=>one (r i)
  choose l lIn using fun i=>hasPoints (r i).fst (reps i).1
  choose k kIn using fun i=>hasPoints (r i).snd (reps i).2
  obtain ⟨p,hp⟩ := hasPoints base baseIn
  let B := Finset.univ.sup (fun i : I=>max (D.d (a i) (l i)) (D.d (a i) (k i)))
  refine ⟨max (D.d 1 p) B,⟨p,hp,le_max_left ..⟩,?_⟩
  intro d atLeft atRight
  have hed : d∈orbitBank H r := read.symm ▸ (show d∈{d : X.Dart | d.fst∈S ∧ d.snd∈S} from ⟨atLeft,atRight⟩)
  obtain ⟨i,h,rfl⟩ := hed
  have atEdge := (edge_transporters_moves moves e h.val (a i) (r i)).mpr (aIn i)
  have bound : max (D.d (a i) (l i)) (D.d (a i) (k i)) ≤ max (D.d 1 p) B := by
    have finiteBound : max (D.d (a i) (l i)) (D.d (a i) (k i)) ≤ B :=
      Finset.le_sup (f:=fun i : I=>max (D.d (a i) (l i)) (D.d (a i) (k i))) (Finset.mem_univ i)
    exact finiteBound.trans (le_max_right ..)
  have moveL : h.val*l i∈P ((h.val • r i).fst) := (equivariant h (r i).fst (l i)).mpr (lIn i)
  have moveR : h.val*k i∈P ((h.val • r i).snd) := (equivariant h (r i).snd (k i)).mpr (kIn i)
  have dL : D.d (h.val*a i) (h.val*l i) ≤ max (D.d 1 p) B :=
    (iso ..).trans_le ((le_max_left ..).trans bound)
  have dR : D.d (h.val*a i) (h.val*k i) ≤ max (D.d 1 p) B :=
    (iso ..).trans_le ((le_max_right ..).trans bound)
  exact ⟨⟨h.val*a i,atEdge,h.val*l i,moveL,dL⟩,⟨h.val*a i,atEdge,h.val*k i,moveR,dR⟩⟩


theorem thickened_piece_quasiconvexity (C K R : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {A : Set G} (qc : SetConvex (wordDistance m) A K) :
    SetConvex (wordDistance m) (Superconvex.neighborhood (wordDistance m) A R) (K+4*R+C) := by
  let D := wordDistance m
  refine hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp A _ K R qc (fun x hx=>hx) ?_
  intro a ha
  exact ⟨a,⟨a,ha,(D.refl a).le.trans (Nat.zero_le R)⟩,(D.refl a).le.trans (Nat.zero_le R)⟩

theorem thickened_piece_equivariant (H : Subgroup G) (P : V → Set G) (R : ℕ)
    (equivariant : ∀ (h : H) (v : V) (x : G),h.val*x∈P (h.val • v) ↔ x∈P v)
    (h : H) (v : V) (x : G) :
    h.val*x∈Superconvex.neighborhood (wordDistance m) (P (h.val • v)) R ↔
      x∈Superconvex.neighborhood (wordDistance m) (P v) R := by
  let D := wordDistance m
  have iso (g x y : G) : D.d (g*x) (g*y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  constructor
  · rintro ⟨y,inY,dist⟩
    let z := h.val⁻¹*y
    have read : h.val*z=y := mul_inv_cancel_left ..
    refine ⟨z,(equivariant h v z).mp (read.symm ▸ inY),?_⟩
    rw [←iso h.val x z,read]
    exact dist
  · rintro ⟨y,inY,dist⟩
    exact ⟨_,(equivariant h v y).mpr inY,(iso h.val x y).trans_le dist⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.uniform_thickening_hits_incident_transporters
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.thickened_piece_equivariant
