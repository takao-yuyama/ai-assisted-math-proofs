import WNGeometrySubgroupPolygon
import WNGeometryPeripheralEnlargement

/-! Local quasiconvexity of a quasiconvex virtually free subgroup in
the original ambient word metric. A finite grammar for its word problem
supplies the comparison triangles. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.AmalgamGrammar
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem sample (m:Marking ev) (H:Subgroup G) (P:Nat) (qc:IsQuasiconvex m H P)
    (a:Arc (wordDistance m)) (h0:a.first∈H) (h1:a.last∈H) :
    ∃p:Nat→G,p 0=a.first ∧ p a.n=a.last ∧ ∀i≤a.n,p i∈H ∧ (wordDistance m).d (a.v i) (p i)≤P := by
  classical
  let f (i) := if hi:i≤a.n then (qc a h0 h1 i hi).choose else 1
  let p (i:Nat) := if i=0 then a.first else if i=a.n then a.last else f i
  refine ⟨p,by simp [p],?_,?_⟩
  · by_cases n:a.n=0
    · have same : a.last=a.first := by change a.v a.n=a.v 0; rw [n]
      simp [p,n,same]
    · simp [p,n]
  · intro i hi
    by_cases left:i=0
    · subst i; rw [show p 0=a.first by simp [p]]
      exact ⟨h0,by change (wordDistance m).d a.first a.first≤P; rw [(wordDistance m).refl]; omega⟩
    by_cases right:i=a.n
    · subst i; rw [show p a.n=a.last by simp [p,left]]
      exact ⟨h1,by change (wordDistance m).d a.last a.last≤P; rw [(wordDistance m).refl]; omega⟩
    simpa [p,f,left,right,hi] using (qc a h0 h1 i hi).choose_spec

/-- All finitely generated subgroups of H are quasiconvex in the ambient
word metric whenever H is quasiconvex and virtually free. -/
theorem subgroup_quasiconvex (m:Marking ev) (H K:Subgroup G) {P:Nat} (qc:IsQuasiconvex m H P)
    (free:FreeSub H) (sub:K≤H) (gen:K.FG) : ∃R,IsQuasiconvex m K R := by
  classical
  let O := wordDistance m
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr (finite_generators m H P qc)
  let _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr gen
  let _ : GroupLaw K := WNPlane.projectLaw K
  obtain ⟨U,evK,⟨mk⟩⟩ := WNPlane.fg_marking K
  let val (t:U) := (evK t).val
  let ks := mk.letters.map val
  let nearBall := (MullerSchupp.Treewidth.finiteBall m 1 (2*P+1)).filter (·∈H)
  let alpha := nearBall++ks
  have allowed (g) (hg:g∈alpha) : g∈H := by
    rcases List.mem_append.mp hg with left|right
    · simpa using (List.mem_filter.mp left).2
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp right; exact sub (evK t).property
  obtain ⟨S,parse⟩ := finite_alphabet_pool H free alpha allowed
  refine ⟨3*P+2*(S.map m.norm.len).sum,?_⟩
  intro a a0 a1 i hi
  obtain ⟨p,p0,pn,approx⟩ := sample m H P qc a (sub a0) (sub a1)
  have step (j) (hj:j<a.n) : (p j)⁻¹*p (j+1)∈nearBall := by
    have ⟨h,dh⟩ := approx j (by omega)
    have ⟨k,dk⟩ := approx (j+1) (by omega)
    have t := O.triangle (p j) (a.v j) (a.v (j+1))
    have u := O.triangle (p j) (a.v (j+1)) (p (j+1))
    rw [O.symm (p j) (a.v j)] at t
    have edge : O.d (a.v j) (a.v (j+1))=1 := by rw [a.iso _ _ (by omega) (by omega)]; omega
    change O.d (a.v j) (p j)≤P at dh
    change O.d (a.v (j+1)) (p (j+1))≤P at dk
    have dist : O.d (p j) (p (j+1))≤2*P+1 := by omega
    apply List.mem_filter.mpr
    refine ⟨MullerSchupp.Treewidth.contains_ball m _ _ _ ?_,by simpa using H.mul_mem (H.inv_mem h) k⟩
    change m.norm.len ((1:G)⁻¹*((p j)⁻¹*p (j+1)))≤2*P+1
    change m.norm.len ((p j)⁻¹*p (j+1))≤2*P+1 at dist
    simpa using dist
  let d : K := ⟨(p a.n)⁻¹*p 0,K.mul_mem (K.inv_mem (pn ▸ a1)) (p0 ▸ a0)⟩
  obtain ⟨w,ew⟩ := mk.generates d
  let tail := w.map val
  have eqTail (u:List U) : value id (u.map val)=(MullerSchupp.GrammarDifferences.read evK u).val := by
    induction u with
    | nil => rfl
    | cons t u ih => exact congrArg (val t * ·) ih
  have allTail (g) (hg:g∈tail) : g∈ks ∧ g∈K := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨List.mem_map_of_mem (mk.all t),(evK t).property⟩
  have tree : Tiled id S (gaps p a.n++tail) := by
    apply parse
    · intro x hx
      rcases List.mem_append.mp hx with gap|member
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp gap
        exact List.mem_append_left _ (step j (List.mem_range.mp hj))
      · exact List.mem_append_right _ (allTail x member).1
    · rw [value_append,gaps_value,show value id tail=d.val from (eqTail w).trans (congrArg Subtype.val ew)]
      change (p 0)⁻¹*p a.n*((p a.n)⁻¹*p 0)=1
      group
  exact polygon_near m K P S a p (fun j hj=>(approx j hj).2) tail (fun g hg=>(allTail g hg).2)
    (pn ▸ a1) tree i hi

#print axioms subgroup_quasiconvex
end WellNestedWordProblem.Geometry.Quasiconvex
