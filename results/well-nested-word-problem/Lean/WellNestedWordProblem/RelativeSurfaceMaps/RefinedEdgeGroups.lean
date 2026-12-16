import WellNestedWordProblem.RelativeSurfaceMaps.RefinedTreeGeometry
import WNBassCylinderDirections

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q))
variable (P : Attachment d W s b)

theorem toHome_surjective (v : V) : Function.Surjective (toHome d v) := by
  intro g
  let k := coord d v
  have fixed : a.act ((MulAut.conj k) (g : G)) v = v := by
    have pair := Cylinders.conjugate_fixes (a := a) k g.property
    change a.act ((MulAut.conj k) (g : G)) (a.act k (home d v)) = a.act k (home d v) at pair
    rwa [locates] at pair
  refine ⟨⟨_,fixed⟩, ?_⟩
  apply Subtype.ext
  change k⁻¹ * (k * (g : G) * k⁻¹) * k = (g : G)
  group

theorem toHome_injective (v : V) : Function.Injective (toHome d v) := by
  intro x y h
  apply Subtype.ext
  have eq := congrArg (fun z : Fix a (d.point (orbitOf a v)) => (z : G)) h
  let k := coord d v
  change k⁻¹ * (x : G) * k = k⁻¹ * (y : G) * k at eq
  have undo := congrArg (fun z : G => k * z * k⁻¹) eq
  simpa only [mul_assoc, mul_inv_cancel, inv_mul_cancel, one_mul, mul_one, mul_inv_cancel_left,
    mul_inv_cancel_right] using undo

/-- The stabilizer of an internal edge is the corresponding local
edge stabilizer, transported by conjugation. -/
noncomputable def internalRim (v : V) (x y : W (orbitOf a v)) :
    (Fix (refinedAction d W s b P) (place W v x) ⊓
      Fix (refinedAction d W s b P) (place W v y) : Subgroup G) ≃*
    (Fix (b (orbitOf a v)) x ⊓ Fix (b (orbitOf a v)) y : Subgroup (Fix a (d.point (orbitOf a v)))) := by
  let A := refinedAction d W s b P
  let H := Fix A (place W v x) ⊓ Fix A (place W v y)
  let K := Fix (b (orbitOf a v)) x ⊓ Fix (b (orbitOf a v)) y
  have under : H ≤ Fix a v := by
    rintro g ⟨hx,_⟩
    exact (refined_collapse d W s b P g _).symm.trans (congrArg Sigma.fst hx)
  let η := (toHome d v).comp (Subgroup.inclusion under)
  have hits (g : H) : η g ∈ K := by
    let g' := Subgroup.inclusion under g
    have one := action_on_fiber d W s b P v x g'
    have two := action_on_fiber d W s b P v y g'
    exact ⟨place_injective W v (one.symm.trans g.property.1),
      place_injective W v (two.symm.trans g.property.2)⟩
  let χ := η.codRestrict K hits
  apply MulEquiv.ofBijective χ
  constructor
  · intro g h eq
    have vals : η g = η h := congrArg Subtype.val eq
    exact Subgroup.inclusion_injective under (toHome_injective d v vals)
  · intro k
    obtain ⟨g,hg⟩ := toHome_surjective d v k.val
    have eq_x := action_on_fiber d W s b P v x g
    have eq_y := action_on_fiber d W s b P v y g
    rw [hg,show (b (orbitOf a v)).act (k : Fix a (d.point (orbitOf a v))) x=x from k.property.1] at eq_x
    rw [hg,show (b (orbitOf a v)).act (k : Fix a (d.point (orbitOf a v))) y=y from k.property.2] at eq_y
    exact ⟨⟨g.val,eq_x,eq_y⟩,Subtype.ext hg⟩

theorem bridge_rim (e : Edge t) :
    Fix (refinedAction d W s b P) (attached (Fiber W) P.pin e) ⊓
      Fix (refinedAction d W s b P) (attached (Fiber W) P.pin e.rev) = Rim (a := a) e := by
  ext g
  constructor
  · rintro ⟨x,y⟩
    exact ⟨(refined_collapse d W s b P g _).symm.trans (congrArg Sigma.fst x),
      (refined_collapse d W s b P g _).symm.trans (congrArg Sigma.fst y)⟩
  · intro h
    have fix := (fixes_dart_iff g e).mpr h
    have one := P.equivariant g e
    have two := P.equivariant g e.rev
    rw [fix] at one
    rw [edge_rev,fix] at two
    exact ⟨one,two⟩

theorem edge_from_set {x y : Bundle W} (p : (refinedTree d W s b P).Adj x y) :
    (∃ (v : V) (u w : W (orbitOf a v)), (s _).Adj u w ∧ x = place W v u ∧ y = place W v w) ∨
      ∃ e : Edge t, x = attached (Fiber W) P.pin e ∧ y = attached (Fiber W) P.pin e.rev := by
  rcases (adjacency (Fiber W) (fiberGraph W s) (fiber_tree W s) (localRoot W s) P.pin).mp p with
    ⟨v,u,w,h,rfl,rfl⟩ | old
  · obtain ⟨u',rfl⟩ := (chart W v).symm.surjective u
    obtain ⟨w',rfl⟩ := (chart W v).symm.surjective w
    refine Or.inl ⟨v,u',w',?_,rfl,rfl⟩
    change (s _).Adj ((chart W v) ((chart W v).symm u')) ((chart W v) ((chart W v).symm w')) at h
    simpa only [Equiv.apply_symm_apply] using h
  · exact Or.inr old

/-- Nontrivial cyclic edge stabilizers of the base and local actions
remain nontrivial cyclic after assembling the trees. -/
theorem refined_infinite_cyclic (old : ∀ e : Edge t,
      Nonempty (Multiplicative ℤ ≃* Rim (a := a) e))
    (local_ : ∀ q (e : Edge (s q)), Nonempty (Multiplicative ℤ ≃* Rim (a := b q) e)) :
    ∀ e : Edge (refinedTree d W s b P),
      Nonempty (Multiplicative ℤ ≃* Rim (a := refinedAction d W s b P) e) := by
  rintro ⟨x,y,h⟩
  rcases edge_from_set d W s b P h with ⟨v,u,w,p,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · obtain ⟨f⟩ := local_ (orbitOf a v) ⟨u,w,p⟩
    exact ⟨f.trans (internalRim d W s b P v u w).symm⟩
  · change Nonempty (Multiplicative ℤ ≃*
      (Fix (refinedAction d W s b P) (attached (Fiber W) P.pin e) ⊓
        Fix (refinedAction d W s b P) (attached (Fiber W) P.pin e.rev) : Subgroup G))
    rw [bridge_rim]
    exact old e

#print axioms internalRim
#print axioms refined_infinite_cyclic
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
