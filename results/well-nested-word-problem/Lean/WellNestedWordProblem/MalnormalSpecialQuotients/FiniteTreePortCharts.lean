import WellNestedWordProblem.MalnormalSpecialQuotients.TranslatedUnmatchedWallSides

/-! Representatives of the geometric edge orbits give all wall
matches and all port identifications. The signs form equivariant
charts once the representative ports satisfy the matching rules. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry MullerSchupp.GroupComparisons WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V W P I : Type} [GroupLaw G] [MulAction G V] [MulAction G W] [MulAction G P]
variable {X : SimpleGraph V} (wallProj : W→V) (siteProj : P→V) (side : W→P→Bool)

structure EdgePortDatum (a b : V) where
  Walls : Type
  Sites : Type
  sites : Nonempty Sites
  wallAction : MulAction (edgeGroup G a b) Walls
  siteAction : MulAction (edgeGroup G a b) Sites
  leftWall : Walls↪W
  rightWall : Walls↪W
  leftSite : Sites→P
  rightSite : Sites→P
  leftWall_at : ∀ w,wallProj (leftWall w)=a
  rightWall_at : ∀ w,wallProj (rightWall w)=b
  leftSite_at : ∀ p,siteProj (leftSite p)=a
  rightSite_at : ∀ p,siteProj (rightSite p)=b
  leftWall_moves : letI := wallAction; ∀ (e : edgeGroup G a b) w,leftWall (e • w)=e.val • leftWall w
  rightWall_moves : letI := wallAction; ∀ (e : edgeGroup G a b) w,rightWall (e • w)=e.val • rightWall w
  leftSite_moves : letI := siteAction; ∀ (e : edgeGroup G a b) x,leftSite (e • x)=e.val • leftSite x
  rightSite_moves : letI := siteAction; ∀ (e : edgeGroup G a b) x,rightSite (e • x)=e.val • rightSite x
  shared : ∀ w p,side (leftWall w) (leftSite p)=side (rightWall w) (rightSite p)
  left_constant : ∀ w,wallProj w=a → w∉Set.range leftWall → ∀ x y,side w (leftSite x)=side w (leftSite y)
  right_constant : ∀ w,wallProj w=b → w∉Set.range rightWall → ∀ x y,side w (rightSite x)=side w (rightSite y)

variable (A : I→X.Dart)
variable (D : ∀ i,EdgePortDatum (G:=G) wallProj siteProj side (A i).fst (A i).snd)
variable (wallNatural : ∀ (g : G) w,wallProj (g • w)=g • wallProj w)
variable (siteNatural : ∀ (g : G) x,siteProj (g • x)=g • siteProj x)
variable (signNatural : ∀ (g : G) w x,side (g • w) (g • x)=side w x)
variable (treeMove : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
variable (distinct : ∀ i j v w,Cross G (A i).fst (A i).snd v w→Cross G (A j).fst (A j).snd v w→i=j)
variable (full : ∀ {x y},X.Adj x y → ∃ i,Cross G (A i).fst (A i).snd x y)

def orbitPortWallMatches (i : I) : WallMatches X (fun v=>{w : W // wallProj w=v}) :=
  letI := (D i).wallAction
  wallMatchesOfEdgeOrbit wallProj wallNatural (D i).leftWall (D i).rightWall
    (D i).leftWall_at (D i).rightWall_at (D i).leftWall_moves (D i).rightWall_moves (A i).adj treeMove safe

include wallNatural in
private theorem orbit_match_projects_to_its_edge (i : I) {w z : W}
    (h : edgeOrbitMatching (G:=G) (D i).leftWall (D i).rightWall w z) :
    Cross G (A i).fst (A i).snd (wallProj w) (wallProj z) := by
  obtain ⟨g,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨g,.inl ⟨by rw [wallNatural,(D i).leftWall_at],by rw [wallNatural,(D i).rightWall_at]⟩⟩
  · exact ⟨g,.inr ⟨by rw [wallNatural,(D i).leftWall_at],by rw [wallNatural,(D i).rightWall_at]⟩⟩

include distinct in
def allOrbitWallMatches : WallMatches X (fun v=>{w : W // wallProj w=v}) where
  related u v := ∃ i,edgeOrbitMatching (G:=G) (D i).leftWall (D i).rightWall u.2.val v.2.val
  edge := by
    rintro u v ⟨i,h⟩
    exact (orbitPortWallMatches wallProj siteProj side A D wallNatural treeMove safe i).edge (x:=u) (y:=v) h
  symm := by
    rintro u v ⟨i,h⟩
    exact ⟨i,(orbitPortWallMatches wallProj siteProj side A D wallNatural treeMove safe i).symm (x:=u) (y:=v) h⟩
  atMostOne := by
    intro u v x y z hx hy
    obtain ⟨i,hx⟩ := hx
    obtain ⟨j,hy⟩ := hy
    have fromI := orbit_match_projects_to_its_edge wallProj siteProj side A D wallNatural i hx
    have fromJ := orbit_match_projects_to_its_edge wallProj siteProj side A D wallNatural j hy
    have eq : i=j := distinct i j _ _ (by rwa [x.property,y.property] at fromI) (by rwa [x.property,z.property] at fromJ)
    subst j
    exact (orbitPortWallMatches wallProj siteProj side A D wallNatural treeMove safe i).atMostOne x y z hx hy

include full in
def allOrbitWallSideCharts :
    WallSideCharts (P:=fun v=>{p : P // siteProj p=v})
      (allOrbitWallMatches wallProj siteProj side A D wallNatural treeMove safe distinct) where
  sign _ w x := side w.val x.val
  boundary _ _ x y := ∃ i,edgeOrbitBoundary G (D i).leftSite (D i).rightSite x.val y.val
  boundary_symm := by
    rintro _ _ _ _ ⟨i,h⟩
    exact ⟨i,(edge_orbit_boundary_symm (G:=G) (D i).leftSite (D i).rightSite _ _).mp h⟩
  boundary_nonempty := by
    intro x y adjacent
    obtain ⟨i,g,h|h⟩ := full adjacent
    all_goals let t := Classical.choice (D i).sites
    · exact ⟨⟨g • (D i).leftSite t,by rw [siteNatural,(D i).leftSite_at,h.1]⟩,
        ⟨g • (D i).rightSite t,by rw [siteNatural,(D i).rightSite_at,h.2]⟩,i,g,t,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨g • (D i).rightSite t,by rw [siteNatural,(D i).rightSite_at,h.2]⟩,
        ⟨g • (D i).leftSite t,by rw [siteNatural,(D i).leftSite_at,h.1]⟩,i,g,t,.inr ⟨rfl,rfl⟩⟩
  matched := by
    rintro u v w z ⟨i,join⟩ x y ⟨j,port⟩
    have edgeI := orbit_match_projects_to_its_edge wallProj siteProj side A D wallNatural i join
    have edgeJ := translated_ports_use_geometric_edge_orbit siteProj siteNatural (D j).leftSite (D j).rightSite
      (D j).leftSite_at (D j).rightSite_at port
    have eq : i=j := distinct i j u v (by rwa [w.property,z.property] at edgeI) (by rwa [x.property,y.property] at edgeJ)
    subst j
    let _ := (D i).wallAction
    exact matched_wall_reads_on_translated_ports wallProj siteProj side wallNatural siteNatural signNatural
      (D i).leftWall (D i).rightWall (D i).leftSite (D i).rightSite (D i).leftWall_at (D i).rightWall_at
      (D i).leftSite_at (D i).rightSite_at (D i).leftWall_moves (D i).rightWall_moves (D i).shared
      safe (A i).adj (w.property.trans x.property.symm) (z.property.trans y.property.symm) join port
  unmatched := by
    rintro u v w missing x y x' y' ⟨i,first⟩ ⟨j,last⟩
    have a := translated_ports_use_geometric_edge_orbit siteProj siteNatural (D i).leftSite (D i).rightSite
      (D i).leftSite_at (D i).rightSite_at first
    have b := translated_ports_use_geometric_edge_orbit siteProj siteNatural (D j).leftSite (D j).rightSite
      (D j).leftSite_at (D j).rightSite_at last
    have eq : i=j := distinct i j u v (by rwa [x.property,y.property] at a) (by rwa [x'.property,y'.property] at b)
    subst j
    let _ := (D i).siteAction
    exact unmatched_wall_constant_on_translated_ports wallProj siteProj side wallNatural siteNatural signNatural
      (D i).leftWall (D i).rightWall (D i).leftSite (D i).rightSite (D i).leftWall_at (D i).rightWall_at
      (D i).leftSite_at (D i).rightSite_at (D i).leftSite_moves (D i).rightSite_moves (D i).left_constant
      (D i).right_constant safe (A i).adj w.val (w.property.trans x.property.symm)
      (w.property.trans x'.property.symm) (y.property.trans y'.property.symm)
      (fun z h e=>missing ⟨⟨z,h.trans y.property⟩,i,e⟩) first last

include full in
def equivariantOrbitWallCharts :
    GroupWallCharts (G:=G) (allOrbitWallMatches wallProj siteProj side A D wallNatural treeMove safe distinct)
      (allOrbitWallSideCharts wallProj siteProj side A D wallNatural siteNatural signNatural treeMove safe distinct full) := by
  apply groupWallChartsFromActions wallProj siteProj wallNatural siteNatural _ _ treeMove
  · intro g u v w z
    exact exists_congr (fun i=>edge_orbit_matching_moves (D i).leftWall (D i).rightWall g w.val z.val)
  · intro g u v x y
    exact exists_congr (fun i=>edge_orbit_boundary_natural (D i).leftSite (D i).rightSite g x.val y.val)
  · intro g v w x
    exact signNatural g w.val x.val

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.equivariantOrbitWallCharts
