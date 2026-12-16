import InvariantGraphColoring.ApproximationLaws
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Agol's invariant proper-colouring measure for a countable
bounded-degree graph. The same law is invariant under every
neighbourhood-preserving permutation, even with infinitely many
edge orbits. -/
namespace InvariantGraphColoring
open Classical Set MeasureTheory Filter
open scoped ENNReal Topology
variable {V:Type} [Countable V] (N:V→Finset V) (k:ℕ) (deg:∀x,(N x).card≤k)

include deg in
theorem exists_invariant_proper_coloring_measure (symm:∀u v,v∈N u → u∈N v) (loopless:∀x,x∉N x) :
    ∃μ:ProbabilityMeasure (V→Fin (k+1)),
      (∀f:V≃V,(∀x,(N x).image f=N (f x)) → μ.map (permute f)=μ) ∧
      ∀ᵐ c ∂μ.toMeasure,∀x y,y∈N x → c x≠c y := by
  classical
  let U:=Ultrafilter.of (atTop:Filter ℕ)
  let ν:=approximate N k deg
  let μ:ProbabilityMeasure (V→Fin (k+1)):=(Ultrafilter.map ν U).lim
  have lim:Tendsto ν (U:Filter ℕ) (𝓝 μ):=(Ultrafilter.map ν U).le_nhds_lim
  refine ⟨μ,?_,?_⟩
  · intro f preserves
    have cont:=ProbabilityMeasure.continuous_map (permute_continuous (p:=k+1) f)
    have left:=cont.continuousAt.tendsto.comp lim
    have same:(fun a:ProbabilityMeasure (V→Fin (k+1))=>a.map (permute f))∘ν=ν:=
      funext fun n=>approximate_invariant N k deg n f preserves
    rw [same] at left
    exact tendsto_nhds_unique left lim
  · have none (x y:V) (edge:y∈N x):μ.toMeasure (Collision x y)=0:=by
      let E:=Collision (p:=k+1) x y
      have prob:=ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto lim (clopen_collision (k+1) x y)
      have prob':Tendsto (fun n=>(ν n).toMeasure E) (U:Filter ℕ) (𝓝 (μ.toMeasure E)):=by
        simpa only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
          using ENNReal.continuous_coe.continuousAt.tendsto.comp prob
      have plus:Tendsto (fun n:ℕ=>k+1+n) (U:Filter ℕ) atTop:=by
        simpa only [Nat.add_comm] using (tendsto_add_atTop_nat (k+1)).mono_left (Ultrafilter.of_le atTop)
      have zero:=ENNReal.tendsto_inv_nat_nhds_zero.comp plus
      exact le_antisymm (le_of_tendsto_of_tendsto' prob' zero
        (fun n=>approximate_collision N k deg symm n (fun eq=>loopless x (eq ▸ edge)) edge)) bot_le
    simp only [ae_all_iff]
    intro x y edge
    exact ae_iff.mpr (by simpa [Collision] using none x y edge)

end InvariantGraphColoring
#print axioms InvariantGraphColoring.exists_invariant_proper_coloring_measure
