import WellNestedWordProblem.CubicalGeometry.FilledFreshEdges
import WellNestedWordProblem.CubicalGeometry.DoubleChamberSheets

/-! At a mixed corner the second fresh edge connects the same
two old chambers. Its endpoint and the other old edge exist
because reference supports match and the developed chamber
contains all edges between its lifted sites. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3000000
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

theorem filled_fresh_completes_mixed_square {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    {x y z w : V} (xy : B.edge x y) (yw : B.edge y w) (zw : B.edge z w)
    (different : y≠z) (diag : x≠w)
    {s t u : U×Bool} (old : P.withConstantBit.edge x y s t) (fresh : M.fresh disc K loops (x,s) (z,u)) :
    ∃ v : U×Bool,M.fresh disc K loops (y,t) (w,v) ∧ P.withConstantBit.edge z w u v := by
  obtain ⟨p,q,atX,atZ,reverse,matched⟩ := fresh
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let ref := filledBoundaryReference disc K loops P label N k paint j
  have dx : Src p.val.1=x := p.property.1.trans (congrArg Prod.fst atX)
  have dz : Dst p.val.1=z := (filled_germ_reverse_source disc K p.val.1).symm.trans
    ((congrArg Src reverse).symm.trans (q.property.1.trans (congrArg Prod.fst atZ)))
  obtain ⟨a,ax,ay⟩ := filled_adjacency_has_germ disc K (S.edges ▸ xy : (H).Adj x y)
  obtain ⟨b,by_,bw⟩ := filled_adjacency_has_germ disc K (S.edges ▸ yw : (H).Adj y w)
  obtain ⟨c,cz,cw⟩ := filled_adjacency_has_germ disc K (S.edges ▸ zw : (H).Adj z w)
  have sq : FilledSquare disc K p.val.1 c a b :=
    filled_four_cycle_is_square disc K S.geometry S.embed loops (dx.trans ax.symm) (cw.trans bw.symm)
      (dz.trans cz.symm) (ay.trans by_.symm) (fun eq=>different (ay.symm.trans (eq.symm.trans dz)))
      (fun eq=>diag (dx.symm.trans (eq.trans cw)))
  have side : Side p.val.1=Side b := filled_directed_side_of_opposite_edge disc K loops S.geometry S.embed sq
  have wallSame : Wall b=Wall p.val.1 := Quotient.sound (Or.inl (Subtype.ext side.symm))
  have edge : P.liftedEdge p.val.2 (y,t.1) := by
    rw [atX]
    exact ⟨xy,old.1⟩
  have reach : ReflTransGen P.liftedEdge p.val.2 (y,t.1) := ReflTransGen.single edge
  have aMissing := filled_color_panel_missing disc K loops P label paint j p
  have noMatch : ∀ v : U,¬P.edge y (Dst b) t.1 v := by
    intro v found
    have adjacent : B.edge y (Dst b) := bw.symm ▸ yw
    exact partial_boundary_wall_has_no_lifted_crossing disc K loops S.geometry S.embed P S.edges aMissing
      reach (show P.liftedEdge (y,t.1) (Dst b,v) from ⟨adjacent,found⟩) by_ rfl wallSame
  have bMissing : filledBankCrossingMissing disc K loops P p.val.1 (y,t.1) := ⟨b,by_,side.symm,noMatch⟩
  have transport := filled_boundary_label_type_preserved disc K loops S.geometry S.embed P S.edges
    S.radius k label N S.near paint j (fun {_ _}=>S.higher) (fun {_ _}=>S.matched)
    reach aMissing bMissing p.property.2.2
  have colour : paint (y,t.1) (label (Wall b))=j := by
    rw [wallSame,←transport.color N]
    exact p.property.2.2
  let p' : FilledColorPanel disc K loops P label paint j := ⟨(b,(y,t.1)),by_,noMatch,colour⟩
  have keys : key p'=key p :=
    Subtype.ext (Prod.ext (reached_sites_eq_of_reach P.liftedEdge (fun {_ _}=>P.lifted_edge_symm) reach).symm
      (Subtype.ext side.symm))
  have joins : M.join (key p',t.2)=(key q,u.2) := by
    rw [keys,←old.2]
    exact matched
  have refs : ref (key q)=filledPanelReference disc K loops P label N k paint j p' := by
    have eq := M.reference (key p',t.2)
    rw [joins] at eq
    exact eq.trans (filled_boundary_reference_of_panel disc K loops S p')
  have opposing : (key q).val.2=Oriented (Rev b) := by
    have eq := M.side (key p',t.2)
    rw [joins] at eq
    rw [←filled_wall_complement_of_germ]
    exact eq
  have includes : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) (Rev b) (paint (y,t.1))∈
      ref (key q) := by
    rw [refs]
    exact (filled_panel_reference_contains_germ disc K loops P label N paint j p').2
  obtain ⟨q',germ,paired,_⟩ :=
    filled_boundary_has_anchored_panel disc K loops P label N k paint j S.geometry S.embed S.edges
      S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) (key q)
      (Rev b) (paint (y,t.1)) includes opposing
  have tip : q'.val.2.1=w := q'.property.1.symm.trans
    ((congrArg Src germ).trans ((filled_germ_reverse_source disc K b).trans bw))
  have atW : q'.val.2=(w,q'.val.2.2) := Prod.ext tip rfl
  refine ⟨(q'.val.2.2,u.2),⟨p',q',rfl,atW,germ,?_⟩,?_,rfl⟩
  · rw [paired]
    exact joins
  · have centers (v : V) : ∃ B' : Graded V,B'.edge=B.edge ∧ B'.level v=0 :=
      ⟨filledGrading disc K S.geometry S.embed loops v,S.edges.symm,
        filled_depth_at_root disc K S.geometry S.embed loops v⟩
    have within : ReflTransGen P.liftedEdge q.val.2 q'.val.2 := by
      change q'.val.2∈(key q).val.1
      rw [←paired]
      exact ReflTransGen.refl
    have Adj : B.edge q.val.2.1 q'.val.2.1 := by rw [atZ,tip]; exact zw
    have edge := P.developed_component_has_induced_edges centers ReflTransGen.refl within Adj
    rw [atZ,atW] at edge
    exact edge.2

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_fresh_completes_mixed_square
