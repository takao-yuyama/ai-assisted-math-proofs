import WellNestedWordProblem.CubicalGeometry.FilledDevelopedBalls

/-! At a sufficiently large stage, one can lift every incident
direction and every square, and retain the descending square
property established by the ball construction. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (root : FilledOrbitVertex disc K)

local notation "B" => (developedBall disc K geometry embed root)
local notation "Site" => (DevelopedSite disc K geometry embed root)
local notation "Birth" => (birth disc K geometry embed root)
local notation "Image" => (developedImage disc K geometry embed root)
local notation "Edge" => (developedEdge disc K geometry embed root)

theorem developed_edge_source {x y : Site} {e : FilledOrbitGerm disc K} (step : Edge x e y) :
    Image x=filledGermSource disc K e := by
  obtain ⟨n,u,v,rfl,rfl,step⟩ := step
  rw [birth_image]
  exact (B n).source step

theorem developed_edge_target {x y : Site} {e : FilledOrbitGerm disc K} (step : Edge x e y) :
    Image y=filledGermTarget disc K e := by
  obtain ⟨n,u,v,rfl,rfl,step⟩ := step
  rw [birth_image]
  exact (B n).target step

theorem developed_edge_reverses {x y : Site} {e : FilledOrbitGerm disc K} (step : Edge x e y) :
    Edge y (reverseFilledGerm disc K e) x := by
  obtain ⟨n,u,v,rfl,rfl,step⟩ := step
  exact develop_stage_edge disc K geometry embed root n ((B n).reverse step)

theorem developed_edge_levels {x y : Site} {e : FilledOrbitGerm disc K} (step : Edge x e y) :
    x.1+1=y.1 ∨ y.1+1=x.1 := by
  obtain ⟨n,u,v,rfl,rfl,step⟩ := step
  rw [birth_level,birth_level]
  exact (B n).levels step

theorem developed_outgoing_exists (x : Site) (e : FilledOrbitGerm disc K)
    (atSrc : filledGermSource disc K e=Image x) : ∃ y,Edge x e y := by
  let i := x.1+1
  obtain ⟨a,eq⟩ := site_in_stage disc K geometry embed root i x (Nat.le_succ _)
  have level : (B i).depth a=x.1 := (birth_level disc K geometry embed root i a).symm.trans (congrArg Sigma.fst eq)
  have source : filledGermSource disc K e=(B i).image a := by rw [←birth_image,eq,atSrc]
  obtain ⟨y,e⟩ := (B i).full_inside a e (by rw [level];exact Nat.lt_succ_self _) source
  exact ⟨Birth i y,eq ▸ develop_stage_edge disc K geometry embed root i e⟩

private theorem two_developed_edges_at_common_stage {x y z : Site} {e f : FilledOrbitGerm disc K}
    (first : Edge x e y) (second : Edge x f z) :
    ∃ (n : ℕ) (a b c : (B n).Site),Birth n a=x ∧ Birth n b=y ∧ Birth n c=z ∧
      (B n).edge a e b ∧ (B n).edge a f c ∧ (B n).depth a+1<n := by
  obtain ⟨i,seenI⟩ := developed_edge_has_stage disc K geometry embed root first
  obtain ⟨j,seenJ⟩ := developed_edge_has_stage disc K geometry embed root second
  let n := max i j+2
  have i_n : i≤n := (le_max_left ..).trans (Nat.le_add_right ..)
  have j_n : j≤n := (le_max_right ..).trans (Nat.le_add_right ..)
  obtain ⟨a,b,fromX,fromY,ab⟩ := seenI n i_n
  obtain ⟨a',c,fromX',fromZ,ac⟩ := seenJ n j_n
  have same : a'=a := birth_injective disc K geometry embed root n (fromX'.trans fromX.symm)
  obtain ⟨a₀,_,earlier,_,_⟩ := seenI i le_rfl
  have depth := (B i).bounded a₀
  have depthEq : (B n).depth a=(B i).depth a₀ :=
    ((birth_level disc K geometry embed root n a).symm.trans (congrArg Sigma.fst (fromX.trans earlier.symm))).trans
      (birth_level disc K geometry embed root i a₀)
  refine ⟨n,a,b,c,fromX,fromY,fromZ,ab,same ▸ ac,?_⟩
  rw [depthEq]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.succ_le_succ depth))
    (Nat.add_le_add_right (le_max_left ..) 2)

theorem developed_edge_unique_target {x y z : Site} {e : FilledOrbitGerm disc K}
    (first : Edge x e y) (second : Edge x e z) : y=z := by
  obtain ⟨n,a,b,c,_,rfl,rfl,ab,ac,_⟩ := two_developed_edges_at_common_stage disc K geometry embed root first second
  exact congrArg (Birth n) ((B n).unique ab ac)

theorem developed_edge_unique_label {x y : Site} {e f : FilledOrbitGerm disc K}
    (first : Edge x e y) (second : Edge x f y) : e=f := by
  obtain ⟨n,a,b,c,_,rfl,eq,ab,ac,_⟩ := two_developed_edges_at_common_stage disc K geometry embed root first second
  have same : c=b := birth_injective disc K geometry embed root n eq
  exact (B n).unique_label ab (same ▸ ac)

theorem developed_square_lifts {x y z : Site} {a b a' b' : FilledOrbitGerm disc K}
    (first : Edge x a y) (second : Edge x b z) (square : FilledSquare disc K a b' b a') :
    ∃ w,Edge y b' w ∧ Edge z a' w := by
  obtain ⟨n,_,v,u,_,rfl,rfl,one,two,inside⟩ :=
    two_developed_edges_at_common_stage disc K geometry embed root first second
  obtain ⟨w,vw,uw⟩ := (B n).square_inside inside one two square
  exact ⟨Birth n w,develop_stage_edge disc K geometry embed root n vw,develop_stage_edge disc K geometry embed root n uw⟩

theorem developed_descending_square {x y z : Site} {a b : FilledOrbitGerm disc K}
    (first : Edge x a y) (second : Edge x b z) (different : y≠z) (downY : y.1+1=x.1) (downZ : z.1+1=x.1) :
    ∃ w p q,Edge y p w ∧ Edge z q w ∧ w.1+1=y.1 ∧ FilledSquare disc K a p b q := by
  obtain ⟨n,u,v,w,rfl,rfl,rfl,uv,uw,_⟩ := two_developed_edges_at_common_stage disc K geometry embed root first second
  simp only [birth_level] at downY downZ
  obtain ⟨t,p,q,vt,wt,depth,square⟩ :=
    (B n).descending_square uv uw (fun eq=>different (congrArg (Birth n) eq)) downY downZ
  exact ⟨Birth n t,p,q,develop_stage_edge disc K geometry embed root n vt,develop_stage_edge disc K geometry embed root n wt,
    by simpa only [birth_level] using depth,square⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.developed_square_lifts
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.developed_descending_square
