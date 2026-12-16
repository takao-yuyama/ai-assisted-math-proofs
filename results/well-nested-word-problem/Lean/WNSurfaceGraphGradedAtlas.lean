import WNSurfaceGraphQuadraticCovers
import WNSurfaceGraphMatchedBoundaries
import WNSurfaceGraphAnnulusWeights
import WNSurfaceGraphCoverCollapse
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceGraph.Schreier
variable {G X J:Type} [Group G]

def boundarySetoid (G:Type) [Group G] : Setoid G where
  r:=Ratio.Same
  iseqv:=⟨fun x=>Or.inl (IsConj.refl x),fun a=>Ratio.Same.symm a,fun a b=>Ratio.Same.trans a b⟩

theorem extend_sizes (a:J→G) (p:J→ℕ) (consistent:∀i j,Ratio.Same (a i) (a j)→p i=p j) :
    ∃d:Grade G,∀j,d.size (a j)=p j := by
  classical
  let cls:G→Quotient (boundarySetoid G):=Quotient.mk _
  let val (q:Quotient (boundarySetoid G)) := if h:∃j,cls (a j)=q then p h.choose else 3
  have c (s x:G) : cls (s*x*s⁻¹)=cls x := Quotient.sound (Or.inl (isConj_iff.mpr ⟨s,rfl⟩).symm)
  have i (x:G) : cls x⁻¹=cls x := Quotient.sound (Or.inr (IsConj.refl _))
  refine ⟨⟨val∘cls,fun s x=>congrArg val (c s x),fun x=>congrArg val (i x)⟩,?_⟩
  intro j
  have inRange:∃i,cls (a i)=cls (a j):=⟨j,rfl⟩
  change val _=_
  rw [show val (cls (a j))=p inRange.choose from dite_eq_left inRange]
  exact consistent _ _ (Quotient.exact inRange.choose_spec)

/-- A marked quadratic family with prescribed compatible periods has
a normal finite-index cover realizing every cyclic intersection. -/
theorem chart_cover [Finite J] (W:J→Word X) (once:Function.Bijective (letterAt W))
    (f:X→G) (p:J→ℕ) (live:∀j,value f (W j)≠1) (large:∀j,2<p j)
    (consistent:∀i j,Ratio.Same (value f (W i)) (value f (W j)) → p i=p j) :
    ∃(N:Subgroup (FreeGroup X)) (_:N.Normal) (_:N.FiniteIndex),
      ∀j (s:FreeGroup X) (k:ℕ),s*(value FreeGroup.of (W j))^k*s⁻¹∈N ↔ p j∣k := by
  classical
  obtain ⟨d,goal⟩:=extend_sizes (fun j=>value f (W j)) p consistent
  let _ := Fintype.ofFinite J
  let ls:List J:=Finset.univ.toList
  have all (j:J) : j∈ls := by simp [ls]
  obtain ⟨Q,_,_,φ,hit⟩:=prescribed_quadratic (ls.map W)
    (by simpa only [←List.flatMap_def] using Sewing.gathered W once ls (Finset.nodup_toList _) all) f d
    (fun w hw=>by obtain ⟨j,_,rfl⟩:=List.mem_map.mp hw; exact ⟨live j,(goal j).symm ▸ large j⟩)
  refine ⟨φ.ker,inferInstance,inferInstance,?_⟩
  intro j s k
  have ord:= (hit (W j) (List.mem_map.mpr ⟨j,all j,rfl⟩)).trans (goal j)
  change φ _=1 ↔ _
  rw [map_mul,map_mul,map_inv,map_pow,←ord,orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro e; have h:=congrArg (fun x=>(φ s)⁻¹*x*φ s) e; simpa [mul_assoc] using h
  · intro e; simp [e]

#print axioms chart_cover
end WellNestedWordProblem.SurfaceGraph.Polygon
