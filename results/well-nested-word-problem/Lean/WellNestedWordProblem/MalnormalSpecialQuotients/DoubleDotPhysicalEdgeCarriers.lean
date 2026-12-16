import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallOrigins
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallChamberConvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCarriers

/-! The intersection of a cut component with a physical link coset
really is a set of origins of the designated finite hyperplane.
The two spread properties imply separation of all distinct labels. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry.TriangleCore
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable (o : V) {D : Finset (Hyperplane X)} {t : Mask X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotPhysicalEdgeCarriers : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Finite L] in
/-- At an origin in the same physical link coset, the actual finite
hyperplane still occurs. The lift uses the marked unit edge and
transports it through the squares for link generators. -/
theorem edge_of_wall_position {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a)
    (x : sites X o) (position : (QuotientGroup.mk x.val : Index E (color X a)) = wallPosition o a u) :
    ∃ y : V, ∃ e : X.edge (color X a) (proj X o x) y, wall X _ e = a := by
  obtain ⟨v,e,start⟩ := positive_edge_at_wall_site o u
  let f := physicalSite o u.val
  let A := DoubleDot.link E (color X a)
  have eq : (QuotientGroup.mk f.val : Index E (color X a)) = QuotientGroup.mk x.val := position.symm
  have mem : f.val⁻¹*x.val ∈ Artin.inducedSubgroup E A := QuotientGroup.eq.mp eq
  obtain ⟨g,read⟩ := (LabelRestriction.range_eq A).symm ▸ mem
  have p := (reaches X o f).reverse.append (reaches X o x)
  have in_link := LabelRestriction.restrict_path A X (read.symm ▸ p)
  obtain ⟨y,newEdge,link_,_⟩ := DoubleDot.carry X (color X a) e in_link
  exact ⟨y,newEdge,link_.symm.trans start⟩

/-- The physical black carrier of a lifted edge chamber, based at
its positive wall origins. -/
def wallCarrier {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a) : Set (sites X o) :=
  CutLocal.wallChamber X o (D : Set (Hyperplane X)) (physicalComponent o u.val).val
    (color X a) (wallPosition o a u)

theorem wall_carrier_contains_origin {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a) :
    physicalSite o u.val ∈ wallCarrier o u := ⟨rfl,rfl⟩

theorem wall_carrier_convex {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a)
    (arc : Arc (metric X o)) (hs : arc.first ∈ wallCarrier o u)
    (ht : arc.last ∈ wallCarrier o u) (i : ℕ) (hi : i ≤ arc.n) : arc.v i ∈ wallCarrier o u :=
  CutLocal.wall_chamber_convex X o _ _ _ _ arc hs ht i hi

/-- Distinct physical edge labels are uniformly apart in a cover
with separated cut chambers and separated wall origins. -/
theorem wall_carriers_apart (R : ℕ) (spread : ArtinWall.WallOriginsSeparate X o R)
    (cutSpread : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
      ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
        ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val, R < dist E x.val y.val)
    {a : Hyperplane X} (u v : WallSite (D := D) (t := t) o a)
    (different : (physicalComponent o u.val,wallPosition o a u) ≠
      (physicalComponent o v.val,wallPosition o a v)) :
    ∀ x ∈ wallCarrier o u, ∀ y ∈ wallCarrier o v, R < dist E x.val y.val := by
  intro x hx y hy
  by_cases chambers : physicalComponent o u.val = physicalComponent o v.val
  · by_contra! close
    obtain ⟨_,a₁,label₁⟩ := edge_of_wall_position o u x hx.2
    obtain ⟨_,a₂,label₂⟩ := edge_of_wall_position o v y hy.2
    have physical := spread (color X a) x y _ _ a₁ a₂ (label₁.trans label₂.symm) close
    exact different (Prod.ext chambers (hx.2.symm.trans (physical.trans hy.2)))
  · exact cutSpread _ _ chambers x hx.1 y hy.1

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.edge_of_wall_position
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_carriers_apart
