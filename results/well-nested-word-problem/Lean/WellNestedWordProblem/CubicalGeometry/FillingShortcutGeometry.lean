import WellNestedWordProblem.CubicalGeometry.FillingShortcutAlphabet

/-! Hyperbolicity and quasiconvexity for the enlarged finite ordinary
marking, with a quantitative comparison of filling depths. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

theorem shortcut_geometry (C Q B : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) :
    ∃δ K : Nat,Rips.FourPoint (wordDistance (shortcutMarking m P B)) δ ∧ ∀i,IsQuasiconvex (shortcutMarking m P B) (P i) K := by
  let v := shortcutMarking m P B
  let O := wordDistance m
  let D := wordDistance v
  have og := OrdinaryHyperbolicity.geodesic m
  have dg := OrdinaryHyperbolicity.geodesic v
  have contract (x y : G) : D.d x y≤O.d x y := shortcut_shorter m P B _
  let M := max 1 B
  have unit (a : Arc O) (short : D.d a.first a.last≤1) (i) (hi : i≤a.n) : D.d a.first (a.v i)≤M := by
    have up : O.d a.first a.last≤M*D.d a.first a.last := shortcut_longer m P B _
    have whole := up.trans (Nat.mul_le_mul_left M short)
    rw [Nat.mul_one,a.endpoints] at whole
    exact (contract _ _).trans ((a.from_first i hi).le.trans (hi.trans whole))
  obtain ⟨δ,hyper⟩ := WellNestedWordProblem.CubicalGeometry.Coning.four_point og dg C M hyp contract unit
  obtain ⟨R,tracks⟩ := ElectricTracking.tracks og dg C M hyp contract unit
  refine ⟨δ,2*R+Q,hyper,?_⟩
  intro i b first last j hj
  obtain ⟨a,src,dst,_⟩ := og b.first b.last
  obtain ⟨k,hk,close⟩ := WellNestedWordProblem.CubicalGeometry.Coning.reverse_tracks contract R a b src dst (tracks a b src dst) j hj
  obtain ⟨x,mem,near⟩ := qc i a (src ▸ first) (dst ▸ last) k hk
  exact ⟨x,mem,(D.triangle _ _ _).trans (Nat.add_le_add close ((contract _ _).trans near))⟩

theorem shortcut_deep {N : (i : I)→Subgroup (P i)} {d : Nat} (B : Nat) (deep : Deep m N (max 1 B*d)) :
    Deep (shortcutMarking m P B) N d := by
  intro i h nonempty
  have large := deep i h nonempty
  have compare := shortcut_longer m P B (h.val:G)
  by_contra! le
  have cap := Nat.mul_le_mul_left (max 1 B) le
  omega

#print axioms shortcut_geometry
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
