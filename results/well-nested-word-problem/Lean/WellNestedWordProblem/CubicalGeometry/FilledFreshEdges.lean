import WellNestedWordProblem.CubicalGeometry.BalancedBoundaryReferences

/-! A pairing of whole boundaries supplies the new edges.
An edge is specified by two opposite crossing germs and the
two sites recovered in the paired lifted chambers. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2500000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "Other" => (filledWallComplement disc K loops)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "XX" => (V×(U×Bool))

structure FilledBoundaryMatching {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1)) where
  join : FilledColorBoundary disc K loops P label paint j×Bool→FilledColorBoundary disc K loops P label paint j×Bool
  involutive : Function.Involutive join
  reference : ∀ p,filledBoundaryReference disc K loops P label N k paint j (join p).1=
    filledBoundaryReference disc K loops P label N k paint j p.1
  side : ∀ p,(join p).1.val.2=Other p.1.val.2
  bit : ∀ p,(join p).2= !p.2

def FilledBoundaryMatching.fresh {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (M : FilledBoundaryMatching disc K loops P label N k paint j) (x y : XX) : Prop :=
  ∃ p q : FilledColorPanel disc K loops P label paint j,
    p.val.2=(x.1,x.2.1) ∧ q.val.2=(y.1,y.2.1) ∧ q.val.1=Rev p.val.1 ∧
      M.join (colorBoundaryOfPanel disc K loops P label paint j p,x.2.2)=
        (colorBoundaryOfPanel disc K loops P label paint j q,y.2.2)

theorem filled_fresh_symmetric {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (M : FilledBoundaryMatching disc K loops P label N k paint j) {x y : XX}
    (fresh : M.fresh disc K loops x y) : M.fresh disc K loops y x := by
  obtain ⟨p,q,atX,atY,reverse,read⟩ := fresh
  have turn : p.val.1=Rev q.val.1 := by rw [reverse,filled_germ_reverse_involutive]
  refine ⟨q,p,atY,atX,turn,?_⟩
  rw [←read,M.involutive]

theorem filled_fresh_flips_bit {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (M : FilledBoundaryMatching disc K loops P label N k paint j) {x y : XX}
    (fresh : M.fresh disc K loops x y) : y.2.2= !x.2.2 := by
  obtain ⟨p,_,_,_,_,read⟩ := fresh
  exact (congrArg Prod.snd read).symm.trans (M.bit (colorBoundaryOfPanel disc K loops P label paint j p,x.2.2))

theorem filled_fresh_reads {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (M : FilledBoundaryMatching disc K loops P label N k paint j) {x y : XX}
    (S : FilledColorCut disc K loops P label N k paint j) (fresh : M.fresh disc K loops x y) :
    ∃ e : E,Src e=x.1 ∧ Dst e=y.1 ∧ paint (x.1,x.2.1) (label (Wall e))=j ∧
      Same N (k+1) (paint (x.1,x.2.1)) (paint (y.1,y.2.1)) (label (Wall e)) := by
  obtain ⟨p,q,atX,atY,reverse,read⟩ := fresh
  have s : Src p.val.1=x.1 := p.property.1.trans (congrArg Prod.fst atX)
  have t : Dst p.val.1=y.1 :=
    (filled_germ_reverse_source disc K p.val.1).symm.trans
      ((congrArg Src reverse).symm.trans (q.property.1.trans (congrArg Prod.fst atY)))
  have sameRef : filledPanelReference disc K loops P label N k paint j q=
      filledPanelReference disc K loops P label N k paint j p := by
    have eq := M.reference (colorBoundaryOfPanel disc K loops P label paint j p,x.2.2)
    rw [read,filled_boundary_reference_of_panel disc K loops S,filled_boundary_reference_of_panel disc K loops S] at eq
    exact eq
  have atRef := (filled_panel_reference_contains_germ disc K loops P label N paint j p).1
  have h : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) p.val.1 (paint p.val.2)∈
      filledPanelReference disc K loops P label N k paint j q := by rwa [sameRef]
  obtain ⟨e,_,_,stamp|stamp⟩ := h
  · exact ⟨p.val.1,s,t,atX ▸ p.property.2.2,atX ▸ atY ▸ ((CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mp stamp).2⟩
  · exact ⟨p.val.1,s,t,atX ▸ p.property.2.2,atX ▸ atY ▸ ((CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mp stamp).2⟩

theorem filled_color_germ_unique_at_site {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (x : V×U) (e f : E) (atE : Src e=x.1) (atF : Src f=x.1)
    (colourE : paint x (label (Wall e))=j) (colourF : paint x (label (Wall f))=j) : e=f := by
  have sameWall : Wall e=Wall f := by
    by_contra diff
    have meet : (filledWallProximity disc K loops S.radius).Adj (Wall e) (Wall f) :=
      ⟨diff,x.1,(filled_wall_support_has_crossing_germ disc K loops _ _).mpr ⟨e,atE,rfl⟩,
        x.1,(filled_wall_support_has_crossing_germ disc K loops _ _).mpr ⟨f,atF,rfl⟩,
        by rw [(filledMetric disc K loops).refl]; exact Nat.zero_le _⟩
    exact S.proper x _ _ (S.near _ _ meet) (colourE.trans colourF.symm)
  have related : Oriented e=Oriented f ∨ Oriented e=Other (Oriented f) := Quotient.exact sameWall
  have banks : Side e=Side f := by
    rcases related with eq|bad
    · exact congrArg Subtype.val eq
    · have both : x.1∈Side e := atE ▸ filled_directed_side_has_source disc K loops e
      have also : x.1∈Side f := atF ▸ filled_directed_side_has_source disc K loops f
      have complement : Side e=(Side f)ᶜ := congrArg Subtype.val bad
      rw [complement] at both
      exact (both also).elim
  have source := atE.trans atF.symm
  exact filled_germs_same_endpoints disc K S.geometry S.embed loops source
    (filled_crossing_target_unique disc K loops source banks)

theorem filled_fresh_unique {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    {x y z : XX} (a : M.fresh disc K loops x y) (b : M.fresh disc K loops x z) : y=z := by
  obtain ⟨p,q,atX,atY,reverse,read⟩ := a
  obtain ⟨p',q',atX',atZ,reverse',read'⟩ := b
  have e := filled_color_germ_unique_at_site disc K loops S (x.1,x.2.1) p.val.1 p'.val.1
    (p.property.1.trans (congrArg Prod.fst atX)) (p'.property.1.trans (congrArg Prod.fst atX'))
    (atX ▸ p.property.2.2) (atX' ▸ p'.property.2.2)
  have panel : p=p' := Subtype.ext (Prod.ext e (atX.trans atX'.symm))
  have paired : (colorBoundaryOfPanel disc K loops P label paint j q,y.2.2)=
      (colorBoundaryOfPanel disc K loops P label paint j q',z.2.2) := by
    rw [←read,←read',panel]
  have qGerm : q.val.1=q'.val.1 := reverse.trans ((congrArg Rev e).trans reverse'.symm)
  have atSame : q.val.2.1=q'.val.2.1 := q.property.1.symm.trans ((congrArg Src qGerm).trans q'.property.1)
  let b := colorBoundaryOfPanel disc K loops P label paint j q
  have aq : q.val.2∈b.val.1 := ReflTransGen.refl
  have bq : q'.val.2∈(colorBoundaryOfPanel disc K loops P label paint j q').val.1 := ReflTransGen.refl
  have ch : b.val.1=(colorBoundaryOfPanel disc K loops P label paint j q').val.1 :=
    congrArg (fun p=>p.1.val.1) paired
  have bq' : q'.val.2∈b.val.1 := by rwa [ch]
  have equal := filled_boundary_chamber_site_unique disc K loops P label paint j S.geometry S.embed S.edges
    b aq bq' atSame
  have source : (y.1,y.2.1)=(z.1,z.2.1) := atY.symm.trans (equal.trans atZ)
  have vertex : y.1=z.1 := congrArg (fun a : V×U=>a.1) source
  have sheet : y.2.1=z.2.1 := congrArg (fun a : V×U=>a.2) source
  have bit : y.2.2=z.2.2 :=
    congrArg (fun a : FilledColorBoundary disc K loops P label paint j×Bool=>a.2) paired
  exact Prod.ext vertex (Prod.ext sheet bit)

theorem filled_fresh_at_germ {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (e : E) (s : U) (d : Bool) (colour : paint (Src e,s) (label (Wall e))=j) :
    ∃ t : U×Bool,M.fresh disc K loops (Src e,(s,d)) (Dst e,t) := by
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let ref := filledBoundaryReference disc K loops P label N k paint j
  let p := filledPanelAt disc K loops S e s colour
  let f := M.join (key p,d)
  have pairedSide : f.1.val.2=Oriented (Rev e) := by
    rw [←filled_wall_complement_of_germ]
    exact M.side (key p,d)
  have same : ref f.1=filledPanelReference disc K loops P label N k paint j p :=
    (M.reference (key p,d)).trans (filled_boundary_reference_of_panel disc K loops S p)
  have token : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) (Rev e) (paint (Src e,s))∈
      ref f.1 := by
    rw [same]
    exact (filled_panel_reference_contains_germ disc K loops P label N paint j p).2
  obtain ⟨q,atGerm,inPair,_⟩ :=
    filled_boundary_has_anchored_panel disc K loops P label N k paint j S.geometry S.embed S.edges
      S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) f.1 (Rev e) (paint (Src e,s)) token pairedSide
  have atSite : q.val.2.1=Dst e :=
    q.property.1.symm.trans ((congrArg Src atGerm).trans (filled_germ_reverse_source disc K e))
  refine ⟨(q.val.2.2,f.2),p,q,rfl,Prod.ext atSite rfl,atGerm,?_⟩
  exact Prod.ext inPair.symm rfl

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_fresh_reads
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_fresh_unique
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_fresh_at_germ
