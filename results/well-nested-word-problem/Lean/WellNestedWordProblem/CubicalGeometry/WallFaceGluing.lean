import WellNestedWordProblem.CubicalGeometry.PolyhedronWeights

namespace WellNestedWordProblem.CubicalGeometry.WallColoring
open Classical Set MeasureTheory
open scoped BigOperators
variable {V P:Type} [Countable V] [Fintype P] (N:V→Finset V) (k:ℕ) (deg:∀x,(N x).card≤k)

noncomputable instance instFintypeWallTypeOfNeZeroNat_wNCubeWallFaceGluing (n:ℕ) (v:V) (p:ℕ) [NeZero p] : Fintype (WallType N n v p) :=
  Fintype.ofFinite _

abbrev ChamberType (s:Finset V):Type:=∀v:s,WallType N k v.val (k+1)

def chamberType (s:Finset V) (c:V→Fin (k+1)) : ChamberType N k s :=
  fun v=>wallType N k v.val c

omit [Countable V] in
theorem isClopen_chamberType_fiber (s:Finset V) (t:ChamberType N k s) :
    IsClopen ((chamberType N k s) ⁻¹' {t}) := by
  have eq:(chamberType N k s) ⁻¹' {t}=⋂v:s,{c | wallType N k v.val c=t v}:=by
    ext c; simp [chamberType,funext_iff]
  rw [eq]
  exact ⟨isClosed_iInter (fun v=>(wallType_clopen N k v.val (t v)).1),
    isOpen_iInter_of_finite (fun v=>(wallType_clopen N k v.val (t v)).2)⟩

include deg in
/-- Integer copies of genuine properly coloured chamber types, with
common positive total degree. Every pair of incident wall
representatives identified by a graph symmetry satisfies all face
matching equations on the full descending colour types. -/
theorem face_gluing (symm:∀u v,v∈N u → u∈N v) (loopless:∀x,x∉N x) (facets:P→Finset V) :
    ∃d:ℕ,0<d ∧ ∃a:∀i,ChamberType N k (facets i)→ℕ,
      (∀i,∑t,a i t=d) ∧
      (∀i t,0<a i t → ∃c:V→Fin (k+1),(∀x y,y∈N x → c x≠c y) ∧ chamberType N k (facets i) c=t) ∧
      ∀i j (v:facets i) (w:facets j) (f:V≃V), (∀x,(N x).image f=N (f x)) → f v.val=w.val →
      ∀c:V→Fin (k+1),
        (∑t:ChamberType N k (facets i) with t v=wallType N k v.val (c∘f),a i t)=
        ∑t:ChamberType N k (facets j) with t w=wallType N k w.val c,a j t := by
  classical
  obtain ⟨μ,invariant,proper⟩:=InvariantGraphColoring.exists_invariant_proper_coloring_measure N k deg symm loopless
  let obs (i:P):=chamberType N k (facets i)
  obtain ⟨d,pos,a,degree,support,join⟩:=Gluing.finite_label_weights μ.toMeasure
    (fun i=>ChamberType N k (facets i)) obs (fun i t=>(isClopen_chamberType_fiber N k (facets i) t).2.measurableSet)
  refine ⟨d,pos,a,degree,?_,?_⟩
  · intro i t live
    by_contra absent
    exact ((support i t).mp live) (measure_mono_null (fun c hc good=>absent ⟨c,good,hc⟩) (ae_iff.mp proper))
  · intro i j v w f move hit c
    let L:=Finset.univ.filter (fun t:ChamberType N k (facets i)=>t v=wallType N k v.val (c∘f))
    let R:=Finset.univ.filter (fun t:ChamberType N k (facets j)=>t w=wallType N k w.val c)
    change (∑t∈L,a i t)=(∑t∈R,a j t)
    apply join
    have edges (x y:V):y∈N x ↔ f y∈N (f x):=by rw [←move]; simp
    have equal:(InvariantGraphColoring.permute f) ⁻¹' (obs i ⁻¹' (L:Set _))=obs j ⁻¹' (R:Set _):=by
      ext z
      change obs i (InvariantGraphColoring.permute f z)∈L ↔ obs j z∈R
      simp only [L,R,Finset.mem_filter,Finset.mem_univ,true_and,obs,chamberType,InvariantGraphColoring.permute,same_iff,
        same_natural N f edges,hit]
    have localMeas:MeasurableSet (obs i ⁻¹' (L:Set _)):=by
      have eq:obs i ⁻¹' (L:Set _)=⋃t∈L,obs i ⁻¹' {t}:=by ext z; simp
      rw [eq]
      exact Finset.measurableSet_biUnion _ (fun t _=>(isClopen_chamberType_fiber N k (facets i) t).2.measurableSet)
    calc
      μ.toMeasure _ = (μ.map (InvariantGraphColoring.permute f)).toMeasure (obs i ⁻¹' (L:Set _)) := by rw [invariant f move]
      _ = μ.toMeasure ((InvariantGraphColoring.permute f) ⁻¹' (obs i ⁻¹' (L:Set _))) :=
        Measure.map_apply (InvariantGraphColoring.permute_continuous f).measurable localMeas
      _ = _ := by rw [equal]

end WellNestedWordProblem.CubicalGeometry.WallColoring
#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.face_gluing
