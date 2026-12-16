import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity

/-! Auxiliary sites distinguish indexed walls that give the same
partition on the original points. At each auxiliary site one
wall changes side, so separation remains locally finite. -/
namespace WellNestedWordProblem.Geometry.Walls

noncomputable section

variable {G X W I : Type} [Group G] [MulAction G X] [MulAction G W]

variable (side : W → X → Bool) (anchor : I → X) (tag : I → Option W)

def wallOnMarkedSite (w : W) (p : G × I) : Bool := by
  classical
  exact if tag p.2=some (p.1⁻¹ • w) then !(side w (p.1 • anchor p.2))
    else side w (p.1 • anchor p.2)

theorem wall_on_plain_site (g : G) (i : I) (w : W) (h : tag i=none) :
    wallOnMarkedSite side anchor tag w (g,i)=side w (g • anchor i) := by
  simp [wallOnMarkedSite,h]

theorem wall_on_own_tag (g : G) (i : I) (w : W) (h : tag i=some w) :
    wallOnMarkedSite side anchor tag (g • w) (g,i)=!(side (g • w) (g • anchor i)) := by
  simp [wallOnMarkedSite,h]

theorem wall_on_other_tag (g : G) (i : I) (w z : W) (h : tag i=some w) (diff : g • w≠z) :
    wallOnMarkedSite side anchor tag z (g,i)=side z (g • anchor i) := by
  unfold wallOnMarkedSite
  apply ite_eq_right
  intro same
  have eq := Option.some.inj (h.symm.trans same)
  exact diff (by simpa only [smul_inv_smul] using congrArg (g • ·) eq)

theorem marked_wall_sites_equivariant
    (natural : ∀ (g : G) w x,side (g • w) (g • x)=side w x) (g : G) (w : W) (p : G×I) :
    wallOnMarkedSite side anchor tag (g • w) (g*p.1,p.2)=wallOnMarkedSite side anchor tag w p := by
  classical
  have loc : (g*p.1) • anchor p.2=g • (p.1 • anchor p.2) := mul_smul ..
  have back : (g*p.1)⁻¹ • (g • w)=p.1⁻¹ • w := by
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  unfold wallOnMarkedSite
  change (if tag p.2=some ((g*p.1)⁻¹ • (g • w)) then !(side (g • w) ((g*p.1) • anchor p.2))
    else side (g • w) ((g*p.1) • anchor p.2))=_
  rw [back,loc,natural]

theorem marked_wall_partitions_are_distinct
    (allTagged : ∀ w : W,∃ (i : I) (g : G) (z : W),tag i=some z ∧ g • z=w)
    (plain : ∀ i : I,∃ j : I,anchor j=anchor i ∧ tag j=none)
    {w v : W} (ne : w≠v) :
    (∃ x : G×I,wallOnMarkedSite side anchor tag w x≠wallOnMarkedSite side anchor tag v x) ∧
    (∃ x : G×I,wallOnMarkedSite side anchor tag w x=wallOnMarkedSite side anchor tag v x) := by
  obtain ⟨i,g,z,isTag,rfl⟩ := allTagged w
  obtain ⟨j,same,atPlain⟩ := plain i
  have left := wall_on_own_tag side anchor tag g i z isTag
  have right := wall_on_other_tag side anchor tag g i z v isTag ne
  have plainLeft := wall_on_plain_site side anchor tag g j (g • z) atPlain
  have plainRight := wall_on_plain_site side anchor tag g j v atPlain
  rw [same] at plainLeft plainRight
  by_cases agree : side (g • z) (g • anchor i)=side v (g • anchor i)
  · exact ⟨⟨(g,i),by rw [left,right,agree];cases side v (g • anchor i) <;> decide⟩,
      ⟨(g,j),plainLeft.trans (agree.trans plainRight.symm)⟩⟩
  · refine ⟨⟨(g,j),by rwa [plainLeft,plainRight]⟩,⟨(g,i),?_⟩⟩
    rw [left,right]
    cases a : side (g • z) (g • anchor i) <;> cases b : side v (g • anchor i) <;> simp_all

theorem marked_wall_separators_are_finite
    (old : ∀ x y : X,{w : W | side w x≠side w y}.Finite)
    (a b : G×I) : {w : W | wallOnMarkedSite side anchor tag w a≠wallOnMarkedSite side anchor tag w b}.Finite := by
  classical
  let atTag (p : G×I) := {w : W | tag p.2=some (p.1⁻¹ • w)}
  have atMostOne (p : G×I) : (atTag p).Finite := by
    unfold atTag
    cases h : tag p.2 with
    | none =>
      convert Set.finite_empty (α:=W) using 1
      ext w
      simp
    | some z =>
      apply (Set.finite_singleton (p.1 • z)).subset
      intro w eq
      change some z=some (p.1⁻¹ • w) at eq
      exact Set.mem_singleton_iff.mpr (by
        simpa only [smul_inv_smul] using (congrArg (p.1 • ·) (Option.some.inj eq)).symm)
  apply (((old (a.1 • anchor a.2) (b.1 • anchor b.2)).union (atMostOne a)).union (atMostOne b)).subset
  intro w sep
  by_cases atA : w∈atTag a
  · exact .inl (.inr atA)
  by_cases atB : w∈atTag b
  · exact .inr atB
  have hA : tag a.2≠some (a.1⁻¹ • w) := atA
  have hB : tag b.2≠some (b.1⁻¹ • w) := atB
  exact .inl (.inl (by simpa only [Set.mem_ofPred_eq,wallOnMarkedSite,ite_eq_right hA,ite_eq_right hB] using sep))

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.marked_wall_partitions_are_distinct
#print axioms WellNestedWordProblem.Geometry.Walls.marked_wall_separators_are_finite
