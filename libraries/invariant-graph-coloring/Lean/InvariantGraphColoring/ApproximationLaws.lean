import InvariantGraphColoring.IIDRecoloring
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace InvariantGraphColoring
open MeasureTheory Classical Set
open scoped ENNReal
variable {V:Type} [Countable V] (N:V→Finset V) (k:ℕ) (deg:∀x,(N x).card≤k)

def Collision {p:ℕ} (x y:V):Set (V→Fin p):={c | c x=c y}

theorem clopen_collision (p:ℕ) (x y:V) : IsClopen (Collision (p:=p) x y) := by
  let test (c:V→Fin p):=(c x,c y)
  have cont:Continuous test:=(continuous_apply x).prodMk (continuous_apply y)
  exact (isClopen_discrete {z:Fin p×Fin p | z.1=z.2}).preimage cont

noncomputable def approximate (n:ℕ) : ProbabilityMeasure (V→Fin (k+1)) :=
  let _ : NeZero (k+1+n):=⟨by omega⟩
  ⟨(iid V (k+1+n)).map (recolor N k deg n),
    inferInstance⟩

theorem approximate_collision (symm:∀u v,v∈N u → u∈N v) (n:ℕ) {x y:V} (ne:x≠y) (edge:y∈N x) :
    (approximate N k deg n).toMeasure (Collision x y)≤((k+1+n:ℕ):ℝ≥0∞)⁻¹ := by
  let _ : NeZero (k+1+n):=⟨by omega⟩
  change (iid V (k+1+n)).map _ _≤_
  rw [Measure.map_apply (recolor_continuous N k deg n).measurable (clopen_collision (k+1) x y).2.measurableSet]
  exact (measure_mono (fun c h=>recolor_conflict N k deg symm n c x y edge h)).trans (iid_collision _ x y ne)

def permute {p:ℕ} (f:V≃V) (c:V→Fin p):V→Fin p := c∘f

theorem permute_continuous {p:ℕ} (f:V≃V) : Continuous (permute (p:=p) f) :=
  continuous_pi (fun i=>continuous_apply (f i))

theorem approximate_invariant (n:ℕ) (f:V≃V) (natural:∀x,(N x).image f=N (f x)) :
    (approximate N k deg n).map (permute f)=approximate N k deg n := by
  let _ : NeZero (k+1+n):=⟨by omega⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((iid V (k+1+n)).map (recolor N k deg n)).map (permute f)=_
  rw [Measure.map_map (permute_continuous f).measurable (recolor_continuous N k deg n).measurable]
  have natural_:(permute f)∘(recolor N k deg n)=(recolor N k deg n)∘(permute f):=
    funext fun c=>(recolor_natural N k deg n f natural c).symm
  rw [natural_,←Measure.map_map (recolor_continuous N k deg n).measurable (permute_continuous f).measurable]
  unfold permute
  rw [shuffle]
  rfl

end InvariantGraphColoring
#print axioms InvariantGraphColoring.approximate_collision
#print axioms InvariantGraphColoring.approximate_invariant
