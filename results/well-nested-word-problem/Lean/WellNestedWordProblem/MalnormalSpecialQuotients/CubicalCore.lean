import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalSites

/-! Restrict a cubical labelling to the halfspace hull. Every
commuting corner still closes and shortest paths stay inside.
The quotient yields a finite cubical local presentation of the
quasiconvex orbit subgroup in the Artin group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical Function
attribute [local instance] Electric.Combing.toGroup
variable {G L:Type} [GroupLaw G] {seeds:List (Set G)} {E:L→L→Prop}

def unoriented (R:V seeds→V seeds→Prop) (x y:V seeds) := R x y ∨ R y x

structure Labeled (seeds:List (Set G)) (E:L→L→Prop) where
  lab : Local E (V seeds)
  covers : ∀x y,(dualGraph seeds).Adj x y ↔ ∃a,unoriented (lab.edge a) x y
  distinct : ∀a b,E a b → ∀x y,unoriented (lab.edge a) x y→¬unoriented (lab.edge b) x y

variable (T:Labeled seeds E) (H:Subgroup G) (o:V seeds)

private def subrel (R:V seeds→V seeds→Prop) (x y:Site H o) := R x.val y.val

private theorem restrict_corner {a b:L} (edge:E a b) (R S:V seeds→V seeds→Prop)
    (intoR:∀{x y},R x y→unoriented (T.lab.edge a) x y)
    (intoS:∀{x y},S x y→unoriented (T.lab.edge b) x y) (corner:Corners R S) :
    Corners (subrel H o R) (subrel H o S) := by
  intro x y z h1 h2
  obtain ⟨t,yt,zt⟩:=corner h1 h2
  have xy:=(T.covers x.val y.val).mpr ⟨a,intoR h1⟩
  have xz:=(T.covers x.val z.val).mpr ⟨b,intoS h2⟩
  have yt':=(T.covers y.val t).mpr ⟨b,intoS yt⟩
  have zt':=(T.covers z.val t).mpr ⟨a,intoR zt⟩
  have diff:y.val≠z.val:=fun eq=>T.distinct a b edge x.val y.val (intoR h1) (eq ▸ intoS h2)
  have hx:=convex y.property.2 z.property.2 (opposite_between xy xz yt' zt' diff)
  exact ⟨⟨t,y.property.1.trans yt'.reachable,hx⟩,yt,zt⟩

def siteLocal : Local E (Site H o) where
  edge a:=subrel H o (T.lab.edge a)
  injective_edges a:=⟨fun _ _=>Subtype.ext ((T.lab.injective_edges a).next ‹_› ‹_›),
    fun _ _=>Subtype.ext ((T.lab.injective_edges a).prev ‹_› ‹_›)⟩
  corners a b e:=by
    let corners:=T.lab.corners a b e
    let p:∀a,∀{x y},T.lab.edge a x y→unoriented (T.lab.edge a) x y:=fun _ {_ _} h=>.inl h
    let n:∀a,∀{x y},swap (T.lab.edge a) x y→unoriented (T.lab.edge a) x y:=fun _ {_ _} h=>.inr h
    exact ⟨restrict_corner T H o e _ _ (p a) (p b) corners.pp,
      restrict_corner T H o e _ _ (n a) (p b) corners.np,
      restrict_corner T H o e _ _ (p a) (n b) corners.pn,
      restrict_corner T H o e _ _ (n a) (n b) corners.nn⟩

theorem connected_site (v:Site H o) : ∃g,Path (siteLocal T H o) (siteBase H o) g v := by
  let height (v:Site H o):=(dualGraph seeds).dist o v.val
  induction n:height v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases eq:o=v.val
    · have same:siteBase H o=v:=Subtype.ext eq
      exact ⟨1,same ▸ Path.nil _⟩
    · obtain ⟨y,e,bt,lt⟩:=descent v.property.1 eq
      let u:Site H o:=⟨y,bt.1,convex (siteBase H o).property.2 v.property.2 bt⟩
      obtain ⟨g,p⟩:=ih (height u) (n ▸ lt) u rfl
      obtain ⟨a,dir|dir⟩:=(T.covers y v.val).mp e
      · exact ⟨_,p.plus a dir⟩
      · exact ⟨_,p.minus a dir⟩

theorem local_core [Finite L] (D:Nat) (qc:IntervalClose (orbit H o) D)
    (conn:ConnectedOrbit H o) (proper:∀R,(ball o R).Finite)
    (mv:∀a,∀h:H,∀{x y},T.lab.edge a x y→T.lab.edge a (translateChoice h.val x) (translateChoice h.val y))
    (f:H→*Artin E) (dev:V seeds→Artin E) (base:dev o=1)
    (step:∀a,∀{x y},T.lab.edge a x y→dev y=dev x*gen E a)
    (at_orbit:∀h:H,dev (translateChoice h.val o)=f h) :
    ∃(W:Type) (_:Finite W) (X:Local E W) (w:W),loops X w=f.range := by
  letI:=siteAction H o conn
  letI:=siteFinite H o D qc conn proper
  let X:=siteLocal T H o
  have stable (a:L) : Equivariant H (X.edge a):=fun h {_ _} e=>mv a h e
  refine ⟨Orbit H (Site H o),inferInstance,quotientLocal X stable,point H (siteBase H o),?_⟩
  exact loops_eq_image X stable (siteBase H o) f (fun v=>dev v.val) base
    (fun a {_ _} e=>step a e) at_orbit (fun h=>connected_site T H o _)

#print axioms local_core
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

