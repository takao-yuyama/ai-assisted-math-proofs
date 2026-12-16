import WNGeometryAxisEnds
import WNGeometryBoundaryComparison

/-! The omitted boundary points form a countable set: each actual
peripheral coset contributes at most its two signed cyclic directions.
Thus the ordinary boundary is totally separated after deletion of a
countable set, starting from the actual marked grammar. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem axis_injective (big:Powers.BigPowers A.gen) (j:J) : Function.Injective (fun z:Int=>A.gen (A.base j)^z) := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  rintro finite
  obtain ⟨n,pos,pow⟩ := finite.exists_pow_eq_one
  have h := AxisSpelling.conjugate_positive_powers (A:=A) big j 1 0 n pos (by simp [pow])
  omega

theorem peripheral_shadows (m:Marking ev) (P:Presentation A) (big:Powers.BigPowers A.gen)
    (r:Ray (wordDistance m) 1) (g:G) (j:J) (R:Nat)
    (close:∀n,∃h∈peripheralSubgroup P j,(wordDistance m).d (r.pt n) (g*h)≤R) :
    ∃b:Bool,Shadows m r (axis g (A.gen (A.base j)) b) := by
  classical
  let O := wordDistance m
  let a := A.gen (A.base j)
  let S := ((P.reps j).map m.norm.len).sum
  have sample (n:Nat) : ∃z:Int,O.d (r.pt n) (g*a^z)≤R+S := by
    obtain ⟨h,hh,dist⟩ := close n
    obtain ⟨f,t,ht,k,eq⟩ := P.spell j h hh
    let z := sign f (k:Int)
    change h=MullerSchupp.CyclicWeightCoordinates.zpow a z*t at eq
    rw [Electric.Combing.integerPower] at eq
    have size : m.norm.len t≤S := List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem ht)
    have diff : O.d (g*h) (g*a^z)=m.norm.len t := by
      rw [O.symm,eq,←mul_assoc]; exact MullerSchupp.CenterGeometry.dist_offset m.norm _ _
    exact ⟨z,(O.triangle ..).trans (Nat.add_le_add dist (diff.le.trans size))⟩
  choose e near using sample
  exact near_one_axis m r g a (axis_injective big j) e (R+S) near

theorem exceptional_countable (m:Marking ev) (P:Presentation A) (big:Powers.BigPowers A.gen)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) :
    {p:Boundary (wordDistance m) (1:G) | PeripheralRay m P (repr p).pt}.Countable := by
  classical
  let O := wordDistance m
  let _ : Finite T := Finite.of_surjective (fun a:{t:T // t∈m.letters}=>a.val) (fun t=>⟨⟨t,m.all t⟩,rfl⟩)
  let _ : Finite J := Finite.of_surjective (fun a:{j:J // j∈P.tags}=>a.val) (fun j=>⟨⟨j,P.allTags j⟩,rfl⟩)
  let _ : Countable G := (show Function.Surjective (MullerSchupp.GrammarDifferences.read ev) from m.generates).countable
  let points (t:G×J×Bool) : Set (Boundary O 1) :=
    {p | Shadows m (repr p) (axis t.1 (A.gen (A.base t.2.1)) t.2.2)}
  have single (t:G×J×Bool) : (points t).Subsingleton := by
    intro p h q k
    have inject : Function.Injective (axis t.1 (A.gen (A.base t.2.1)) t.2.2) := by
      intro i j eq
      unfold axis at eq
      have pow := mul_left_cancel eq
      have e := axis_injective big t.2.1 pow
      by_cases flag:t.2.2=true <;> simp [flag] at e <;> omega
    have same := shadow_unique m C hyp _ inject h k
    exact (point_repr p).symm.trans ((Quotient.sound (s:=equivalence O 1) same).trans (point_repr q))
  apply (Set.countable_iUnion (fun t=>(single t).countable)).mono
  rintro p ⟨g,j,R,near⟩
  obtain ⟨b,hit⟩ := peripheral_shadows m P big (repr p) g j R near
  exact Set.mem_iUnion.mpr ⟨(g,j,b),hit⟩

theorem marked_grammar_boundary (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K) :
    ∃D:Set (Boundary (wordDistance m) (1:G)),D.Countable ∧ TotallySeparatedSpace (Dᶜ:Set (Boundary (wordDistance m) (1:G))) := by
  obtain ⟨⟨B,blocked⟩,embedded,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let excluded := {p:Boundary (wordDistance m) (1:G) | PeripheralRay m P (repr p).pt}
  exact ⟨excluded,exceptional_countable m P big C hyp,nonperipheral_totally_separated m P sound big embedded C hyp B blocked⟩

#print axioms marked_grammar_boundary
end WellNestedWordProblem.Geometry.RayBoundary
