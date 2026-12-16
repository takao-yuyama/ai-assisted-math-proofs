import WNGeometryAmalgamFactorPools
import WNGeometryQuasiconvexGenerators

/-! Context-free word problems of virtually free subgroups give finite
ambient group values for all subwords of null-word parses on any prescribed
finite alphabet lying in the subgroup. -/
namespace WellNestedWordProblem.Geometry.AmalgamGrammar
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G]

theorem finite_alphabet_pool (H:Subgroup G) [Group.FG H] (vf:MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree H)
    (alpha:List G) (part:∀x∈alpha,x∈H) :
    ∃S:List G,∀w:List G,(∀g∈w,g∈alpha) → value id w=1 → Tiled id S w := by
  classical
  obtain ⟨T,ev,⟨m⟩⟩ := WNPlane.fg_marking H
  let extra := {g:G // g∈alpha}
  let v : T⊕extra → H := Sum.elim ev (fun x=>⟨x.val,part x.val x.property⟩)
  let mark : TreeAdjoiningLanguages.MonoidWordMarking.Marking v := {
    letters := m.letters.map Sum.inl ++ alpha.attach.map Sum.inr
    all := by rintro (a|b) <;> simp [m.all]
    generates := by
      intro h
      obtain ⟨w,rfl⟩ := m.generates h
      refine ⟨w.map Sum.inl,?_⟩
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (ev a * ·) ih }
  obtain ⟨palette,S,_,_,letters,localParse⟩ := factor_pool H ⊥ bot_le (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark) vf
  refine ⟨S,?_⟩
  intro w ok e
  apply localParse w
  · intro x hx
    exact letters (.inr ⟨x,ok x hx⟩,false)
  · simpa using e

end WellNestedWordProblem.Geometry.AmalgamGrammar

namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.AmalgamGrammar
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Triangulation (Intervals)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def prefixAt (o:G) (w:List G) (i:Nat) := o*value id (w.take i)

private theorem at_append (o:G) (u v:List G) : prefixAt o (u++v) u.length = o*value id u := by
  simp [prefixAt]

/-- Chords of a bounded-value binary derivation are bounded in the
ambient word metric, even if its leaves are arbitrary group elements. -/
theorem bounded_intervals (m:Marking ev) (S:List G) (o:G) {w:List G} (d:Tiled id S w)
    (whole left right:List G) (eq:left++w++right=whole) :
    Intervals (fun i j=>(wordDistance m).d (prefixAt o whole i) (prefixAt o whole j)≤(S.map m.norm.len).sum)
      left.length (left++w).length := by
  let O := wordDistance m
  have chord (p v q:List G) (full:p++v++q=whole) (node:value id v∈S) :
      O.d (prefixAt o whole p.length) (prefixAt o whole (p++v).length)≤(S.map m.norm.len).sum := by
    have occurs := List.mem_map_of_mem (f:=m.norm.len) node
    have small : m.norm.len (value id v)≤(S.map m.norm.len).sum :=
      List.single_le_sum (fun x _=>Nat.zero_le x) _ occurs
    have first : prefixAt o whole p.length=o*value id p := by simpa [←full,List.append_assoc] using at_append o p (v++q)
    have last : prefixAt o whole (p++v).length=o*value id (p++v) := by simpa [←full] using at_append o (p++v) q
    rw [first,last,value_append]
    change m.norm.len ((o*value id p)⁻¹*(o*(value id p*value id v)))≤_
    simpa [mul_assoc] using small
  induction d generalizing left right with
  | empty h =>
    exact .edge (by simp) (by simp) (chord left [] right eq h)
  | letter a h =>
    exact .edge (by simp) (by simp) (chord left [a] right eq (by simpa using h))
  | @join u v h x y ih jh =>
    have l := ih left (v++right) (by simpa [List.append_assoc] using eq)
    have r := jh (left++u) right (by simpa [List.append_assoc] using eq)
    exact .join (by simp) (by simp) (chord left (u++v) right eq h) l (by simpa [List.append_assoc] using r)

#print axioms bounded_intervals
end WellNestedWordProblem.Geometry.Quasiconvex
