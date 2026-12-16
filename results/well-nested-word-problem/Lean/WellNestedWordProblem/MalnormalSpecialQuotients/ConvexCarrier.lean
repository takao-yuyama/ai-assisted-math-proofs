import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalCore

/-! The entire connected halfspace hull of an arbitrary point set
inherits the given cubical labelling. Its component quotient has
a natural local map to the original finite model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical Function
attribute [local instance] Electric.Combing.toGroup
variable {G L:Type} [GroupLaw G] {seeds:List (Set G)} {E:L→L→Prop}
variable (Y:Set (V seeds)) (o:V seeds)
def Interior:= {v:V seeds//(dualGraph seeds).Reachable o v ∧ contains Y v}
def distinguished (at_:o∈Y):Interior Y o:=⟨o,.refl _,contains_self at_⟩
variable (T:Labeled seeds E)
def insideEdge (R:V seeds→V seeds→Prop) (x y:Interior Y o):Prop:=R x.val y.val

theorem inside_corner {a b:L} (edge:E a b) (R S:V seeds→V seeds→Prop)
    (dirR:∀{x y},R x y→unoriented (T.lab.edge a) x y)
    (dirS:∀{x y},S x y→unoriented (T.lab.edge b) x y) (cs:Corners R S):
    Corners (insideEdge Y o R) (insideEdge Y o S):=by
  intro x y z xy xz
  obtain ⟨t,yt,zt⟩:=cs xy xz
  have e:=(T.covers x.val y.val).mpr ⟨a,dirR xy⟩
  have f:=(T.covers x.val z.val).mpr ⟨b,dirS xz⟩
  have g:=(T.covers y.val t).mpr ⟨b,dirS yt⟩
  have h:=(T.covers z.val t).mpr ⟨a,dirR zt⟩
  have ne:y.val≠z.val:=fun eq=>T.distinct a b edge x.val y.val (dirR xy) (eq ▸ dirS xz)
  exact ⟨⟨t,y.property.1.trans g.reachable,convex y.property.2 z.property.2 (opposite_between e f g h ne)⟩,yt,zt⟩

def insideLocal:Local E (Interior Y o) where
  edge a:=insideEdge Y o (T.lab.edge a)
  injective_edges a:=⟨fun _ _=>Subtype.ext ((T.lab.injective_edges a).next ‹_› ‹_›),
    fun _ _=>Subtype.ext ((T.lab.injective_edges a).prev ‹_› ‹_›)⟩
  corners a b e:=by
    let c:=T.lab.corners a b e
    let p:∀a,∀{x y},T.lab.edge a x y→unoriented (T.lab.edge a) x y:=fun _ {_ _} h=>.inl h
    let n:∀a,∀{x y},swap (T.lab.edge a) x y→unoriented (T.lab.edge a) x y:=fun _ {_ _} h=>.inr h
    exact ⟨inside_corner Y o T e _ _ (p a) (p b) c.pp,inside_corner Y o T e _ _ (n a) (p b) c.np,
      inside_corner Y o T e _ _ (p a) (n b) c.pn,inside_corner Y o T e _ _ (n a) (n b) c.nn⟩

theorem inside_connected (at_:o∈Y) (v:Interior Y o):∃g,Path (insideLocal Y o T) (distinguished Y o at_) g v:=by
  let height (v:Interior Y o):=(dualGraph seeds).dist o v.val
  induction n:height v using Nat.strong_induction_on generalizing v with
  | h n ih=>
    by_cases eq:o=v.val
    · exact ⟨1,(show distinguished Y o at_=v from Subtype.ext eq) ▸ Path.nil _⟩
    · obtain ⟨u,uv,bt,ln⟩:=descent v.property.1 eq
      let k:Interior Y o:=⟨u,bt.1,convex (contains_self at_) v.property.2 bt⟩
      obtain ⟨g,hg⟩:=ih (height k) (n ▸ ln) k rfl
      obtain ⟨a,h|h⟩:=(T.covers u v.val).mp uv
      · exact ⟨_,hg.plus a h⟩
      · exact ⟨_,hg.minus a h⟩

#print axioms insideLocal
#print axioms inside_connected
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

