import WellNestedWordProblem.MalnormalSpecialQuotients.WallIncidenceOrbitBanks

/-! If two adjacent vertices carry the same wall, the wall
matching crosses their common tree edge. Finite orbits of
local matches then give finite edge orbits on the support tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {V : Type} {X : SimpleGraph V} {W P : V → Type} (F : WallMatches X W)

abbrev MatchingGerms := {ab : (Σ v,W v) × (Σ v,W v) // F.related ab.1 ab.2}

def dartOfMatch (a : MatchingGerms F) : X.Dart :=
  ⟨(a.val.1.1,a.val.2.1),F.edge a.property⟩

def wallOfMatch (a : MatchingGerms F) : GlobalWall F :=
  F.globalWall a.val.1.1 a.val.1.2

theorem reverse_match_wall (a : MatchingGerms F) :
    wallOfMatch F ⟨(a.val.2,a.val.1),F.symm a.property⟩=wallOfMatch F a :=
  (global_wall_of_matching F a.property).symm

private theorem related_chain_contains_cut_crossing (d : X.Dart) {a b : Σ v,W v}
    (connected : F.connected a b) (cross : transverseSign d a.1≠transverseSign d b.1) :
    ∃ z : MatchingGerms F,wallOfMatch F z=F.globalWall a.1 a.2 ∧ (dartOfMatch F z).edge=d.edge := by
  induction connected with
  | rel x y edge =>
    let z : MatchingGerms F := ⟨(x,y),edge⟩
    refine ⟨z,rfl,?_⟩
    by_contra outside
    have crossing : (X.deleteEdges {d.edge}).Adj x.1 y.1 :=
      deleteEdges_adj.mpr ⟨F.edge edge,by simpa [dartOfMatch,z] using outside⟩
    exact cross (transverse_sign_reachable d crossing.reachable)
  | refl => exact (cross rfl).elim
  | symm x y related ih =>
    obtain ⟨z,hz,read⟩ := ih (fun same=>cross same.symm)
    exact ⟨z,hz.trans (Quotient.sound related),read⟩
  | trans x y z h _ left right =>
    by_cases step : transverseSign d x.1=transverseSign d y.1
    · obtain ⟨u,read,hit⟩ := right (fun same=>cross (step.trans same))
      exact ⟨u,read.trans (Quotient.sound h).symm,hit⟩
    · exact left step

theorem wall_match_realizes_support_edge (tree : X.IsTree) (w : GlobalWall F) (d : X.Dart)
    (atLeft : d.fst∈wallVertices F w) (atRight : d.snd∈wallVertices F w) :
    ∃ a : MatchingGerms F,wallOfMatch F a=w ∧ dartOfMatch F a=d := by
  obtain ⟨x,left⟩ := atLeft
  obtain ⟨y,right⟩ := atRight
  have conn : F.connected ⟨d.fst,x⟩ ⟨d.snd,y⟩ := Quotient.exact (left.trans right.symm)
  have cross : transverseSign d d.fst≠transverseSign d d.snd := by
    rw [(transverse_sign_at_endpoints tree d).1,(transverse_sign_at_endpoints tree d).2]
    decide
  obtain ⟨a,read,atDart⟩ := related_chain_contains_cut_crossing F d conn cross
  change s(a.val.1.1,a.val.2.1)=s(d.fst,d.snd) at atDart
  rcases Sym2.eq_iff.mp atDart with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨a,read.trans left,Dart.ext _ _ (Prod.ext u v)⟩
  · refine ⟨⟨(a.val.2,a.val.1),F.symm a.property⟩,
      (reverse_match_wall F a).trans (read.trans left),Dart.ext _ _ (Prod.ext v u)⟩

variable {G : Type} [GroupLaw G] [MulAction G V]
variable (B : WallSideCharts (P:=P) F) (C : GroupWallCharts (G:=G) F B)

@[instance_reducible] def assembledMatchAction : MulAction G (MatchingGerms F) where
  smul g z := ⟨(wallChartMap F B (C.chart g) z.val.1,wallChartMap F B (C.chart g) z.val.2),
    ((C.chart g).correspondence _ _).mpr z.property⟩
  one_smul z := Subtype.ext (Prod.ext (C.wall_one z.val.1) (C.wall_one z.val.2))
  mul_smul g h z := Subtype.ext (Prod.ext (C.wall_mul g h z.val.1) (C.wall_mul g h z.val.2))

theorem wall_edges_have_stabilizer_orbit_bank (tree : X.IsTree)
    (moves : ∀ (g : G) {u v : V},X.Adj u v → X.Adj (g • u) (g • v))
    (treeMoves : ∀ g v,(C.chart g).treeMap v=g • v)
    (finiteMatches : letI := assembledMatchAction F B C
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (MatchingGerms F))) (w : GlobalWall F) :
    letI := assembledWallAction F B C
    letI := treeDartAction (G:=G) moves
    HasOrbitBank (MulAction.stabilizer G w) {d : X.Dart | d.fst∈wallVertices F w ∧ d.snd∈wallVertices F w} := by
  let _ := assembledWallAction F B C
  let _ := treeDartAction (G:=G) moves
  let _ := assembledMatchAction F B C
  have equivariant (g : G) (a : MatchingGerms F) : wallOfMatch F (g • a)=g • wallOfMatch F a := rfl
  have mapDart (g : G) (a : MatchingGerms F) : dartOfMatch F (g • a)=g • dartOfMatch F a :=
    Dart.ext _ _ (Prod.ext (treeMoves g a.val.1.1) (treeMoves g a.val.2.1))
  have bank := equivariant_image_orbit_bank (equivariant_fiber_orbit_bank finiteMatches
    (wallOfMatch F) equivariant w) (dartOfMatch F) mapDart
  convert bank using 1
  ext d
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,wall,eq⟩ := wall_match_realizes_support_edge F tree w d a b
    exact ⟨z,wall,eq⟩
  · rintro ⟨z,wall,rfl⟩
    exact ⟨⟨z.val.1.2,wall⟩,⟨z.val.2.2,(global_wall_of_matching F z.property).symm.trans wall⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.wall_edges_have_stabilizer_orbit_bank
