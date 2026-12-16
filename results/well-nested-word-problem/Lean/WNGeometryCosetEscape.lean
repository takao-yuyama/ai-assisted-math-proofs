import WNGeometrySubgroupIntersection
import WNGeometryBoundedDiameter

/-! A non-virtually-free subgroup cannot be covered by a bounded
neighbourhood of a translate of a virtually free subgroup. This
failure of coverage occurs within a uniform distance of every point
of the former subgroup, independent of the translate. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def CosetNear (m:Marking ev) (H:Subgroup G) (g:G) (R:Nat) (x:G) : Prop :=
  ∃h∈H,(wordDistance m).d x (g*h)≤R

theorem free_of_coset_cover (m:Marking ev) (H V:Subgroup G) (fre:FreeSub H)
    (g:G) (R:Nat) (covers:∀v∈V,CosetNear m H g R v) : FreeSub V := by
  classical
  let O := wordDistance m
  let J := H.map (MulAut.conj g).toMonoidHom
  let e := H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  have jf : FreeSub J := free_under_embedding e.symm.toMonoidHom e.symm.injective fre
  let W := R+O.d 1 g⁻¹
  obtain ⟨M,intersection⟩ := coarse_intersection m V J 0 W
  have close (x:G) (hx:x∈V) : ∃v∈V⊓J,O.d x v≤M := by
    obtain ⟨h,hh,d⟩ := covers x hx
    have j : g*h*g⁻¹∈J := ⟨h,hh,rfl⟩
    have dist : O.d (g*h) (g*h*g⁻¹)=O.d 1 g⁻¹ := by
      have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (g*h) 1 g⁻¹
      change O.d ((g*h)*1) (g*h*g⁻¹)=O.d 1 g⁻¹ at eq
      simpa using eq
    apply intersection x x (g*h*g⁻¹) hx j (by rw [O.refl])
    have tr := O.triangle x (g*h) (g*h*g⁻¹)
    rw [dist] at tr
    exact tr.trans (Nat.add_le_add_right d _)
  let pool := MullerSchupp.Treewidth.finiteBall m 1 M
  let rep (b:G) : V := if hb:b∈V then ⟨b,hb⟩ else 1
  let _ : (J.subgroupOf V).FiniteIndex := index_of_right_cover (J.subgroupOf V) (pool.map rep) (by
    intro x
    obtain ⟨v,hv,near⟩ := close x x.property
    let b := v⁻¹*x.val
    have mem : b∈V := V.mul_mem (V.inv_mem hv.1) x.property
    have within : O.d 1 b=O.d x.val v := by
      have eq := MullerSchupp.CenterGeometry.dist_translate m.norm v 1 b
      change O.d (v*1) (v*b)=O.d 1 b at eq
      simpa [b,O.symm x.val v] using eq.symm
    have inpool : b∈pool := MullerSchupp.Treewidth.contains_ball m 1 _ M (show O.d 1 b≤M by rw [within]; exact near)
    refine ⟨rep b,List.mem_map_of_mem inpool,?_⟩
    change x.val*(rep b).val⁻¹∈J
    simpa [rep,mem,b,mul_assoc] using hv.2)
  exact finite_index_intersection J V jf

/-- All cosets have the same escape radius for a prescribed thickness. -/
theorem uniform_coset_escape (m:Marking ev) (H V:Subgroup G) (fre:FreeSub H) (non:¬FreeSub V) (R:Nat) :
    ∃L,∀g:G,∀v∈V,∃x∈V,(wordDistance m).d v x≤L ∧ ¬CosetNear m H g R x := by
  classical
  let O := wordDistance m
  have avoid (b:G) : ∃k∈V,¬CosetNear m H b R k := by
    by_contra! bad
    exact non (free_of_coset_cover m H V fre b R bad)
  choose k kin escapes using avoid
  let pool := MullerSchupp.Treewidth.finiteBall m 1 R
  let L := (pool.map (fun b=>O.d 1 (k b))).sum
  refine ⟨L,?_⟩
  intro g v hv
  by_cases hit:CosetNear m H g R v
  · obtain ⟨h,hh,range⟩ := hit
    let b := v⁻¹*(g*h)
    have shift (u x y:G) : O.d (u*x) (u*y)=O.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm u x y
    have member : b∈pool := by
      apply MullerSchupp.Treewidth.contains_ball m
      change O.d 1 b≤R
      have e := shift v⁻¹ v (g*h)
      simpa [b] using e.le.trans range
    have limit : O.d 1 (k b)≤L := List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem member)
    refine ⟨v*k b,V.mul_mem hv (kin b),?_,?_⟩
    · simpa using (shift v 1 (k b)).le.trans limit
    · rintro ⟨c,hc,dist⟩
      apply escapes b
      refine ⟨h⁻¹*c,H.mul_mem (H.inv_mem hh) hc,?_⟩
      have e := shift v⁻¹ (v*k b) (g*c)
      have eq : b*(h⁻¹*c)=v⁻¹*(g*c) := by dsimp [b]; group
      rw [eq]; simpa using e.le.trans dist
  · exact ⟨v,hv,by rw [O.refl]; omega,hit⟩

#print axioms uniform_coset_escape
end WellNestedWordProblem.Geometry.Walls
