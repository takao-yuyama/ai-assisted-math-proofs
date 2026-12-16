import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotPhysicalEdgeCarriers

/-! The actual carrier of a black wall component is realized at all
of its developed vertices. Deck transformations therefore act on
these geometric carriers through their two component labels. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallCarrierAction : DecidableEq (Hyperplane X) := Classical.decEq _
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}

/-- Every vertex of the physical carrier is the origin of an actual
lifted line in the same black wall component label. -/
theorem wall_carrier_realized (u : WallSite (D := D) (t := t) o a)
    (x : sites X o) (inside : x ∈ wallCarrier o u) :
    ∃ v : WallSite (D := D) (t := t) o a, physicalSite o v.val = x ∧
      physicalComponent o v.val = physicalComponent o u.val ∧ wallPosition o a v = wallPosition o a u := by
  obtain ⟨y,edge,label⟩ := edge_of_wall_position o u x inside.2
  let v₀ := (proj X o x,CutLocal.sheet X o x)
  let v₁ := (y,v₀.2 + unit X a)
  let e : (cover X).edge (color X a) v₀ v₁ := ⟨edge,by
    change v₀.2+unit X a = v₀.2+unit X (wall X _ edge)
    rw [label]⟩
  have axis_eq : axisOf e = a := label
  have off : a ∉ D := fun h => Finset.disjoint_left.mp u.val.property.1 u.property h
  have phase (j : Hyperplane X) (hj : j ∈ D) : v₀.2 j = t j :=
    CutLocal.in_phase X o (D : Set (Hyperplane X)) t (physicalComponent o u.val) inside.1 j hj
  have walk : Path (cover X) (o,0) x.val ((line e).corner ∅) :=
    (line_start e).symm ▸ CutLocal.lifted X o x
  obtain ⟨w,face,read⟩ := site_for_coordinate (line e) walk
  have keep : a ∈ w.face.axes := by
    rw [face]
    change a ∈ {axisOf e}
    rw [axis_eq]
    exact Finset.mem_singleton_self _
  have avoid : Disjoint w.face.axes D := by
    rw [face]
    change Disjoint {axisOf e} D
    rw [axis_eq]
    exact Finset.disjoint_singleton_left.mpr off
  have phase_w (j : Hyperplane X) (hj : j ∈ D) : w.face.sheet j = t j :=
    (congrArg (fun C : Cube X => C.sheet j) face).trans (phase j hj)
  let v : WallSite (D := D) (t := t) o a := ⟨⟨w,avoid,phase_w⟩,keep⟩
  have exact_site : physicalSite o v.val = x := Subtype.ext read
  refine ⟨v,exact_site,Subtype.ext ?_,?_⟩
  · change CutLocal.label X o _ (physicalSite o v.val) = (physicalComponent o u.val).val
    rw [exact_site]
    exact inside.1
  · change (QuotientGroup.mk (coordinate v.val.val) : ArtinWords.Index E (color X a)) = _
    exact (congrArg QuotientGroup.mk read).trans inside.2

def wallDeck (g : End (Foot (X := X) (o,0))) (u : WallSite (D := D) (t := t) o a) :
    WallSite (D := D) (t := t) o a :=
  ⟨⟨deck _ g u.val.val,u.val.property⟩,u.property⟩

omit [Finite L] [Finite V] in
theorem wall_deck_connected (g : End (Foot (X := X) (o,0))) {u v : WallSite (D := D) (t := t) o a}
    (seen : WallConnected u v) : WallConnected (wallDeck g u) (wallDeck g v) := by
  induction seen with
  | rel _ _ e => exact .rel _ _ (deck_le _ g e)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

/-- The geometric black carrier moves equivariantly under the
deck action of the original based face group. -/
theorem move_wall_carrier (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (g : End (Foot (X := X) (o,0))) (u : WallSite (D := D) (t := t) o a)
    {x y : sites X o} (move : y.val = word g*x.val) (inside : x ∈ wallCarrier o u) :
    y ∈ wallCarrier o (wallDeck g u) := by
  obtain ⟨v,exact_site,cut_,coset⟩ := wall_carrier_realized u x inside
  have path := (wall_component_iff_labels sy ir v u).mpr ⟨cut_,coset⟩
  obtain ⟨new_cut,new_link⟩ := (wall_component_iff_labels sy ir _ _).mp (wall_deck_connected g path)
  have same : wallCarrier o (wallDeck g v) = wallCarrier o (wallDeck g u) := by
    unfold wallCarrier
    rw [new_cut,new_link]
  have at_y : physicalSite o (wallDeck g v).val = y := by
    apply Subtype.ext
    change coordinate (deck _ g v.val.val) = y.val
    rw [deck_coordinate,move]
    exact congrArg (fun z : sites X o => word g*z.val) exact_site
  rw [←same,←at_y]
  exact wall_carrier_contains_origin _ _

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_carrier_realized
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.move_wall_carrier
