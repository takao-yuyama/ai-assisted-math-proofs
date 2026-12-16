import InvariantGraphColoring.RecoloringTopology
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform

namespace InvariantGraphColoring
open MeasureTheory Classical Set
open scoped ENNReal
variable {V:Type}

noncomputable def uniformSite (p:ℕ) [NeZero p] : Measure (Fin p) := (PMF.uniformOfFintype (Fin p)).toMeasure

instance instIsProbabilityMeasureFinUniformSite (p:ℕ) [NeZero p] : IsProbabilityMeasure (uniformSite p) := by
  unfold uniformSite; infer_instance

noncomputable def iid (V:Type) (p:ℕ) [NeZero p] : Measure (V→Fin p) := Measure.infinitePi (fun _:V=>uniformSite p)

instance instIsProbabilityMeasureForallFinIid (p:ℕ) [NeZero p] : IsProbabilityMeasure (iid V p) := by unfold iid; infer_instance

theorem shuffle (p:ℕ) [NeZero p] (f:V≃V) :
    (iid V p).map (fun c=>c∘f)=iid V p := by
  have eq:(fun c:V→Fin p=>c∘f)=MeasurableEquiv.piCongrLeft (fun _:V=>Fin p) f.symm := by
    funext c x
    simpa only [Equiv.symm_apply_apply,Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:V=>Fin p) f.symm c (f x)).symm
  rw [eq]; exact Measure.infinitePi_map_piCongrLeft (fun _:V=>uniformSite p) f.symm

private theorem atom (p:ℕ) [NeZero p] (a:Fin p) : uniformSite p {a}=(p:ℝ≥0∞)⁻¹ := by
  rw [uniformSite,PMF.toMeasure_uniformOfFintype_apply {a} (measurableSet_singleton _)]
  simp

theorem pair_atom (p:ℕ) [NeZero p] (x y:V) (ne:x≠y) (a:Fin p) :
    iid V p {c | c x=a ∧ c y=a}=(p:ℝ≥0∞)⁻¹*(p:ℝ≥0∞)⁻¹ := by
  classical
  let S:Finset V:={x,y}
  have eq:{c:V→Fin p | c x=a ∧ c y=a}=Set.pi (S:Set V) (fun _=>{a}):=by
    ext c
    simp [S,Set.pi]
  rw [eq,iid,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _)]
  simp [S,ne,atom,pow_two]

/-- Independent colours agree at any two distinct vertices with
probability at most the reciprocal of the starting palette size. -/
theorem iid_collision (p:ℕ) [NeZero p] (x y:V) (ne:x≠y) :
    iid V p {c | c x=c y} ≤ (p:ℝ≥0∞)⁻¹ := by
  classical
  let E (a:Fin p):Set (V→Fin p):={c | c x=a ∧ c y=a}
  have incl:{c:V→Fin p | c x=c y} ⊆ ⋃a,E a := by
    intro c h; exact mem_iUnion.mpr ⟨c x,rfl,h.symm⟩
  refine (measure_mono incl).trans ((measure_iUnion_le E).trans ?_)
  simp only [E,pair_atom p x y ne,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne p) (by simp),one_mul]

end InvariantGraphColoring
#print axioms InvariantGraphColoring.shuffle
#print axioms InvariantGraphColoring.iid_collision
