import WellNestedWordProblem.RelativeSurfaceMaps.TransportedForest
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeAttachments

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q))

@[instance_reducible] def dartAction : MulAction G (Edge t) where
  smul := a.onEdge
  one_smul := edge_one a
  mul_smul := edge_mul a

@[instance_reducible] def baseAction : MulAction G V where
  smul := a.act
  one_smul := a.unit
  mul_smul := a.mul

abbrev Bundle := Σ v, Fiber W v

/-- The action of the original directed edge stabilizer on the
representative local tree, transported from the physical endpoint. -/
def PortElliptic : Prop :=
  ∀ e : Edge t, ∃ u : W (orbitOf a e.src),
    ∀ g : G, a.onEdge g e = e →
      (b (orbitOf a e.src)).act (localElement d W g ⟨e.src, orbitOf a e.src, u, rfl⟩) u = u

structure Attachment where
  pin : ∀ e : Edge t, Fiber W e.src
  equivariant : let _ := bundleAction d W s b
    ∀ (g : G) (e : Edge t),
      g • LocalReplacement.attached (Fiber W) pin e =
        LocalReplacement.attached (Fiber W) pin (a.onEdge g e)

theorem exists_attachment (ell : PortElliptic d W s b) : Nonempty (Attachment d W s b) := by
  let _ := bundleAction d W s b
  let _ := dartAction (a := a)
  let _ := baseAction (a := a)
  have fixed (e : Edge t) : ∃ x : Bundle W, x.1 = e.src ∧
      ∀ g : G, g • e = e → g • x = x := by
    obtain ⟨u, hu⟩ := ell e
    let w : Point W := ⟨e.src, orbitOf a e.src, u, rfl⟩
    refine ⟨toBundle W w, rfl, fun g hg => ?_⟩
    change toBundle W (move d W s b g w) = toBundle W w
    apply congrArg (toBundle W)
    apply point_ext W (x := move d W s b g w) (y := w)
    · exact congrArg Edge.src hg
    · rfl
    · exact heq_of_eq (hu g hg)
  obtain ⟨f, base, eq⟩ := TreeOfTrees.attaching_points (G := G) Sigma.fst Edge.src
    (collapse_equivariant d W s b) (fun _ _ => rfl) fixed
  have cast_base (e : Edge t) : (f e).2.val.base = e.src :=
    (f e).2.property.trans (base e)
  let pin (e : Edge t) : Fiber W e.src := ⟨(f e).2.val, cast_base e⟩
  have rebase (z : Point W) (v v' : V) (at_v : z.base = v) (at_v' : z.base = v') :
      (⟨v, ⟨z, at_v⟩⟩ : Bundle W) = ⟨v', ⟨z, at_v'⟩⟩ := by
    subst v
    subst v'
    rfl
  have same (e : Edge t) : LocalReplacement.attached (Fiber W) pin e = f e :=
    rebase (f e).2.val e.src (f e).1 (cast_base e) (f e).2.property
  refine ⟨pin, fun g e => ?_⟩
  rw [same, same]
  exact (eq g e).symm

variable (P : Attachment d W s b)
noncomputable def localRoot (v : V) : Fiber W v := (chart W v).symm (s _).root

noncomputable def refinedTree := LocalReplacement.replacement (Fiber W) (fiberGraph W s)
  (fiber_tree W s) (localRoot W s) P.pin

noncomputable def refinedAction : Action G (Bundle W) (refinedTree d W s b P) :=
  let _ := bundleAction d W s b
  LocalReplacement.action a (Fiber W) (fiberGraph W s) (fiber_tree W s)
    (localRoot W s) P.pin (internal_move d W s b) P.equivariant

@[simp] theorem refined_collapse (g : G) (x : Bundle W) :
    (refinedAction d W s b P |>.act g x).1 = a.act g x.1 :=
  collapse_equivariant d W s b g x

theorem preserves_old_edge (e : Upper t) :
    Fix a e.val ⊓ Fix a (t.parent e.val) =
      Fix (refinedAction d W s b P) (LocalReplacement.attached (Fiber W) P.pin (downward e)) ⊓
      Fix (refinedAction d W s b P) (LocalReplacement.attached (Fiber W) P.pin (downward e).rev) := by
  ext k
  constructor
  · rintro ⟨h, j⟩
    have efix : a.onEdge k (downward e) = downward e := Edge.ext h j
    have left := P.equivariant k (downward e)
    have right := P.equivariant k (downward e).rev
    rw [efix] at left
    rw [edge_rev, efix] at right
    exact ⟨left, right⟩
  · rintro ⟨h, j⟩
    exact ⟨(refined_collapse d W s b P k _).symm.trans (congrArg Sigma.fst h),
      (refined_collapse d W s b P k _).symm.trans (congrArg Sigma.fst j)⟩

#print axioms exists_attachment
#print axioms preserves_old_edge
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
