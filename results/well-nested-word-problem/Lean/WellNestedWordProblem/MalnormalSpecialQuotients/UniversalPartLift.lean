import Mathlib.Combinatorics.Quiver.ReflQuiver
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedElevationSimple

/-! When the group of a part injects, its connected lift inside
the ambient cover is the universal cover of that part. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials
noncomputable section

variable {C : Type} [Preorder C] (P : C → Prop) (o : FreeGroupoid C) (a : Slice P o)

abbrev localBase := FreeGroupoid.mk (projected P o a)
abbrev SameLift := {b : Slice P o // inPart P o b = inPart P o a}

private theorem route_map_injective
    (inject : Function.Injective ((fromPart P).mapEnd (localBase P o a)))
    {x : FreeGroupoid {u // P u}} {p q : localBase P o a ⟶ x}
    (h : (fromPart P).map p = (fromPart P).map q) : p = q := by
  apply (cancel_mono (Groupoid.inv q)).mp
  apply inject
  change (fromPart P).map (p ≫ Groupoid.inv q) = (fromPart P).map (q ≫ Groupoid.inv q)
  rw [(fromPart P).map_comp,(fromPart P).map_comp,h]

/-- Embed the universal cover of a part in the ambient face cover,
using the chosen lift of its basepoint. -/
def embedLocalCover (u : Site (localBase P o a)) : SameLift P o a := by
  let b : Slice P o := ⟨⟨u.face.val,a.val.route ≫ (fromPart P).map u.route⟩,u.face.property⟩
  have comp : inPart P o a = inPart P o b := (component_iff P o).mpr ⟨u.route,rfl⟩
  exact ⟨b,comp.symm⟩

/-- Faithful inclusion identifies the two lifted component orders. -/
def localCoverOrderIso (inject : Function.Injective ((fromPart P).mapEnd (localBase P o a))) :
    Site (localBase P o a) ≃o SameLift P o a where
  toEquiv := Equiv.ofBijective (embedLocalCover P o a) (by
    constructor
    · rintro ⟨x,p⟩ ⟨y,q⟩ same
      have face : x = y := Subtype.ext (congrArg (fun u : SameLift P o a => u.val.val.face) same)
      subst y
      have site_eq := congrArg (fun u : SameLift P o a => u.val.val) same
      change (⟨x.val,a.val.route ≫ (fromPart P).map p⟩ : Site o) =
        ⟨x.val,a.val.route ≫ (fromPart P).map q⟩ at site_eq
      have paths := eq_of_heq (Site.mk.inj site_eq).2
      have eq := route_map_injective P o a inject ((cancel_epi a.val.route).mp paths)
      cases eq
      rfl
    · intro b
      obtain ⟨p,read⟩ := (component_iff P o).mp b.property.symm
      use ⟨projected P o b.val,p⟩
      apply Subtype.ext
      apply Subtype.ext
      change (⟨b.val.val.face,a.val.route ≫ (fromPart P).map p⟩ : Site o) = b.val.val
      exact congrArg (Site.mk b.val.val.face) read)
  map_rel_iff' := by
    intro x y
    let F := fromPart P
    let r : o ⟶ F.obj (localBase P o a) := a.val.route
    constructor
    · rintro ⟨f,h⟩
      have arrow : x.face ≤ y.face := f
      let e : x.face ⟶ y.face := homOfLE arrow
      have projected_arrow : F.map (FreeGroupoid.homMk e) =
          FreeGroupoid.homMk (homOfLE (show x.face.val ≤ y.face.val from arrow)) :=
        FreeGroupoid.map_map_homMk _ _
      refine ⟨arrow,route_map_injective P o a inject ((cancel_epi r).mp ?_)⟩
      change r ≫ F.map (x.route ≫ FreeGroupoid.homMk e) = r ≫ F.map y.route
      rw [F.map_comp,←Category.assoc,projected_arrow]
      exact h
    · rintro ⟨arrow,h⟩
      let e : x.face ⟶ y.face := homOfLE arrow
      refine ⟨arrow,?_⟩
      change (r ≫ F.map x.route) ≫ F.map (FreeGroupoid.homMk e) = r ≫ F.map y.route
      rw [Category.assoc,←F.map_comp,h]

/-- A component of the lifted part is simply connected whenever
its based group maps injectively to the ambient group. -/
theorem same_lift_simple (inject : Function.Injective ((fromPart P).mapEnd (localBase P o a)))
    (root : FreeGroupoid (SameLift P o a)) : Subsingleton (End root) :=
  simple_of_order_iso (localCoverOrderIso P o a inject).symm upstairs_loops root

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover.same_lift_simple
