import WellNestedWordProblem.MalnormalSpecialQuotients.AssembledTransverseWalls
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! A marking edge crossing a transverse tree wall lies a
bounded word distance from its actual edge transporter coset. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))

def edgeTransporters (a d : X.Dart) : Set G :=
  {g | (translateTreeDart moves g a).edge=d.edge}

theorem edge_transporters_reverse (a d : X.Dart) : edgeTransporters moves a d.symm=edgeTransporters moves a d := by
  ext g
  change (translateTreeDart moves g a).edge=d.symm.edge ↔ (translateTreeDart moves g a).edge=d.edge
  rw [d.edge_symm]

theorem edge_transporter_iff_coset (safe : WithoutInversions G X)
    (a d : X.Dart) {g : G} (hg : g∈edgeTransporters moves a d) (x : G) :
    x∈edgeTransporters moves a d ↔ g⁻¹*x∈edgeGroup G a.fst a.snd := by
  change (translateTreeDart moves g a).edge=d.edge at hg
  change (translateTreeDart moves x a).edge=d.edge ↔ g⁻¹*x∈edgeGroup G a.fst a.snd
  rw [←hg]
  constructor
  · intro eq
    have same : s(x • a.fst,x • a.snd)=s(g • a.fst,g • a.snd) := eq
    rcases Sym2.eq_iff.mp same with ⟨one,two⟩|⟨one,two⟩
    · exact ⟨by change (g⁻¹*x) • a.fst=a.fst;rw [mul_smul,one,inv_smul_smul],
        by change (g⁻¹*x) • a.snd=a.snd;rw [mul_smul,two,inv_smul_smul]⟩
    · have fst : (g⁻¹*x) • a.fst=a.snd := by rw [mul_smul,one,inv_smul_smul]
      have snd : (g⁻¹*x) • a.snd=a.fst := by rw [mul_smul,two,inv_smul_smul]
      exact (safe _ a.adj fst snd).elim
  · rintro ⟨l,r⟩
    have lhs : x • a.fst=g • a.fst := by
      change (g⁻¹*x) • a.fst=a.fst at l
      exact (by simpa only [mul_smul,smul_inv_smul] using congrArg (g • ·) l)
    have rhs : x • a.snd=g • a.snd := by
      change (g⁻¹*x) • a.snd=a.snd at r
      exact (by simpa only [mul_smul,smul_inv_smul] using congrArg (g • ·) r)
    exact Sym2.eq_iff.mpr (.inl ⟨lhs,rhs⟩)

theorem transverse_unit_crossings_have_near_transporters (tree : X.IsTree)
    (m : Marking ev) (base : V) (e : X.Dart) :
    ∃ R,∀ (d : X.Dart), (edgeTransporters moves e d).Nonempty →
      ∀ x y : G, (wordDistance m).d x y=1 →
        transverseSign d (x • base)≠transverseSign d (y • base) →
        ∃ z∈edgeTransporters moves e d,(wordDistance m).d x z≤R := by
  classical
  let _ := treeDartAction (G:=G) moves
  let D := wordDistance m
  have translate (g x y : G) : D.d (g*x) (g*y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  let I := {h : G // D.d 1 h=1}
  let _ : Finite I := ((marked_unit_ball_finite m).subset
    (show {h : G | D.d 1 h=1}⊆{h | D.d 1 h≤1} from fun _ h=>h.le)).to_subtype
  let F := {d : X.Dart // (∃ h : I,transverseSign d base≠transverseSign d (h.val • base)) ∧
    (edgeTransporters moves e d).Nonempty}
  have cutFinite : {d : X.Dart | ∃ h : I,transverseSign d base≠transverseSign d (h.val • base)}.Finite := by
    simp only [Set.ofPred_exists]
    exact Set.finite_iUnion (fun h=>finite_separating_tree_darts tree base (h.val • base))
  let _ : Finite F := (cutFinite.subset (show {d : X.Dart |
    (∃ h : I,transverseSign d base≠transverseSign d (h.val • base)) ∧
      (edgeTransporters moves e d).Nonempty}⊆_ from fun _ h=>h.1)).to_subtype
  let _ : Fintype F := Fintype.ofFinite F
  let chooseMove (u : F) := u.property.2.choose
  let R := Finset.univ.sup (fun d : F=>D.d 1 (chooseMove d))
  refine ⟨R,?_⟩
  intro d hits x y len cuts
  let src : X.Dart := x⁻¹ • d
  let h : I := ⟨x⁻¹*y,by
    simpa only [inv_mul_cancel] using (translate x⁻¹ x y).trans len⟩
  have read : x • src=d := smul_inv_smul x d
  have first := transverse_sign_moves moves x src base
  have second := transverse_sign_moves moves x src (h.val • base)
  change transverseSign (x • src) (x • base)=_ at first
  change transverseSign (x • src) (x • ((x⁻¹*y) • base))=_ at second
  rw [read] at first
  rw [read,←mul_smul,mul_inv_cancel_left] at second
  have crossed : transverseSign src base≠transverseSign src (h.val • base) := by
    rwa [←first,←second]
  have transport (g : G) (u v : X.Dart) (same : u.edge=v.edge) : (g • u).edge=(g • v).edge := by
    change s(u.fst,u.snd)=s(v.fst,v.snd) at same
    change s(g • u.fst,g • u.snd)=s(g • v.fst,g • v.snd)
    rcases Sym2.eq_iff.mp same with ⟨a,b⟩|⟨a,b⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨congrArg (g • ·) a,congrArg (g • ·) b⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨congrArg (g • ·) a,congrArg (g • ·) b⟩)
  obtain ⟨g,hg⟩ := hits
  have hasMove : (edgeTransporters moves e src).Nonempty := by
    refine ⟨x⁻¹*g,?_⟩
    change ((x⁻¹*g) • e).edge=(x⁻¹ • d).edge
    rw [mul_smul]
    exact transport x⁻¹ (g • e) d hg
  let u : F := ⟨src,⟨h,crossed⟩,hasMove⟩
  let z := x * chooseMove u
  have within : z∈edgeTransporters moves e d := by
    change ((x*chooseMove u) • e).edge=d.edge
    rw [mul_smul,←read]
    exact transport x (chooseMove u • e) src u.property.2.choose_spec
  refine ⟨z,within,?_⟩
  have small : D.d 1 (chooseMove u)≤R := Finset.le_sup
    (f:=fun u : F=>D.d 1 (chooseMove u)) (Finset.mem_univ u)
  exact (by simpa only [mul_one,z] using (translate x 1 (chooseMove u)).trans_le small)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_unit_crossings_have_near_transporters
