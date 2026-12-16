import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotElevations
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopment

/-! Restricting a local Salvetti model to a path component leaves
all developed coordinates and loops at its basepoint unchanged. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
variable {L V : Type} {E : L → L → Prop} (X : Local E V) (o : V)

abbrev LocalComponent := {x : V // ∃ w, Path X o w x}

def componentFoot : LocalComponent X o := ⟨o,1,Path.nil o⟩

private theorem reached_across {x y : V} (r : ∃ w, Path X o w x)
    (b : Bool) (a : L) (step_ : step X b a x y) : ∃ w, Path X o w y := by
  obtain ⟨g,p⟩ := r
  cases b
  · exact ⟨_,p.minus a step_⟩
  · exact ⟨_,p.plus a step_⟩

private theorem same_corner (s t : Bool) (a b : L) (comm : E a b)
    {x y z : LocalComponent X o} (xy : step X s a x.val y.val) (xz : step X t b x.val z.val) :
    ∃ w : LocalComponent X o, step X t b y.val w.val ∧ step X s a z.val w.val := by
  obtain ⟨w,yw,zw⟩ := signed_corners X s t a b comm xy xz
  exact ⟨⟨w,reached_across X o y.property t b yw⟩,yw,zw⟩

/-- The local cubical model on the component through the given foot. -/
def componentLocal : Local E (LocalComponent X o) where
  edge a u v := X.edge a u.val v.val
  injective_edges a := by
    constructor
    · intro x y z p q
      exact Subtype.ext ((X.injective_edges a).next p q)
    · intro x y z p q
      exact Subtype.ext ((X.injective_edges a).prev p q)
  corners a b comm := by
    exact ⟨fun {x y z} h k => same_corner X o true true a b comm (x := x) (y := y) (z := z) h k,
      fun {x y z} h k => same_corner X o false true a b comm (x := x) (y := y) (z := z) h k,
      fun {x y z} h k => same_corner X o true false a b comm (x := x) (y := y) (z := z) h k,
      fun {x y z} h k => same_corner X o false false a b comm (x := x) (y := y) (z := z) h k⟩

theorem component_forget {x y : LocalComponent X o} {g : Artin E}
    (p : Path (componentLocal X o) x g y) : Path X x.val g y.val := by
  induction p with
  | nil => exact .nil _
  | plus a _ edge ih => exact ih.plus a edge
  | minus a _ edge ih => exact ih.minus a edge

theorem component_lift {x y : V} {g : Artin E} (p : Path X x g y)
    (hx : ∃ w, Path X o w x) (hy : ∃ w, Path X o w y) :
    Path (componentLocal X o) ⟨x,hx⟩ g ⟨y,hy⟩ := by
  induction p with
  | nil => exact .nil _
  | plus a p edge ih =>
    obtain ⟨_,reach⟩ := hx
    exact (ih ⟨_,reach.append p⟩).plus a edge
  | minus a p edge ih =>
    obtain ⟨_,reach⟩ := hx
    exact (ih ⟨_,reach.append p⟩).minus a edge

theorem component_connected (v : LocalComponent X o) :
    ∃ g,Path (componentLocal X o) (componentFoot X o) g v := by
  obtain ⟨w,h⟩ := v.property
  exact ⟨w,component_lift X o h (componentFoot X o).property v.property⟩

theorem component_loops :
    loops (componentLocal X o) (componentFoot X o) = loops X o := by
  ext g
  exact ⟨component_forget X o,fun p => component_lift X o p
    (componentFoot X o).property (componentFoot X o).property⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
variable {L V : Type} {E : L → L → Prop} {X : Local E V}

theorem component_sites (o : V) :
    sites (componentLocal X o) (componentFoot X o) = sites X o := by
  ext g
  constructor
  · rintro ⟨x,p⟩
    exact ⟨x.val,component_forget X o p⟩
  · rintro ⟨x,p⟩
    let r := componentFoot X o
    exact ⟨⟨x,g,p⟩,component_lift X o p r.property ⟨g,p⟩⟩

/-- Keep exactly the component of a peripheral immersion through
a specified lifted point. -/
def peripheralComponent (Z : Peripheral X) (p : Z.W) : Peripheral X where
  W := LocalComponent Z.Y p
  Y := componentLocal Z.Y p
  vertex := fun v => Z.vertex v.val
  map_edge := fun a {u v} h => Z.map_edge a (show Z.Y.edge a u.val v.val from h)

end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.component_lift
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.component_sites
