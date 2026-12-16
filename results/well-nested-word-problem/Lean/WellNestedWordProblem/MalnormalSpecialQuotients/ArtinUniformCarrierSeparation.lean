import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankPositiveEdges
import WellNestedWordProblem.MalnormalSpecialQuotients.NarrowVoltageWalls

/-! A normal Artin refinement controls all short deck
displacements and simultaneously embeds every wall bank. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {L V : Type} [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTArtinUniformCarrierSeparation : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

omit [Finite V] in
theorem finite_normal_artin_kernel_for_short_deck_displacement
    (R : ℕ) (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E), N.toSubgroup≤given.toSubgroup ∧
      ∀ (g : loops X o), g.val∈N.toSubgroup → ∀ x : sites X o,
        (metric X o).d x (g • x)≤R → g=1 := by
  classical
  let _ : Group.ResiduallyFinite (Artin E) := (Artin.good_artin L E).1
  let F := (finite_ball E R).toFinset.erase 1
  obtain ⟨M,avoid⟩ := WellNestedWordProblem.CubicalGeometry.Depth.avoid F (by simp [F])
  let N := given⊓M
  refine ⟨N,inf_le_left,?_⟩
  intro g hg x close
  by_contra neq
  let h := x.val⁻¹*g.val*x.val
  have nontrivial : h≠1 := by
    intro hEq
    have eq : x.val*h*x.val⁻¹=g.val := by dsimp [h]; group
    rw [hEq,mul_one,mul_inv_cancel] at eq
    exact neq (Subtype.ext eq.symm)
  have short : size E h≤R := by
    change size E (x.val⁻¹*(g.val*x.val))≤R at close
    simpa only [h,mul_assoc] using close
  have seen : h∈F := Finset.mem_erase.mpr ⟨nontrivial,(finite_ball E R).mem_toFinset.mpr short⟩
  apply avoid h seen
  change h∈M.toSubgroup
  simpa only [h,inv_inv] using Subgroup.Normal.conj_mem
    (inferInstance : M.toSubgroup.Normal) g.val hg.2 x.val⁻¹

theorem finite_normal_artin_kernel_for_wall_banks (R : ℕ) (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E), N.toSubgroup≤given.toSubgroup ∧
      ∀ (a : L) (d : DevelopedEdge X o a),
        let B := positiveWallBank X o a (QuotientGroup.mk d.initial.val)
        ∀ (g : loops X o), g.val∈N.toSubgroup → ∀ x∈B, ∀ y∈B,
          (metric X o).d x (g • y)≤R → g • B=B := by
  obtain ⟨M,wide⟩ := spread_cover X R
  let N := given⊓M
  let q := QuotientGroup.mk' M.toSubgroup
  refine ⟨N,inf_le_left,?_⟩
  intro a d
  let B := positiveWallBank X o a (QuotientGroup.mk d.initial.val)
  change ∀ (g : loops X o), g.val∈N.toSubgroup → ∀ x∈B, ∀ y∈B,
    (metric X o).d x (g • y)≤R → g • B=B
  intro g hg x hx y hy near
  obtain ⟨u,readU,physicalU⟩ := developed_edge_at_positive_wall_origin X o d x hx
  obtain ⟨v,readV,physicalV⟩ := developed_edge_at_positive_wall_origin X o d y hy
  have forget (z : sites X o) : proj X o (g • z)=proj X o z :=
    (Development.deck_fibers X o _ _).mpr ⟨g,rfl⟩
  let v' : DevelopedEdge X o a := {
    initial := g • v.initial
    terminal := g • v.terminal
    advance := by
      change g.val*v.terminal.val=(g.val*v.initial.val)*gen E a
      rw [v.advance,mul_assoc]
    projects := by
      rw [forget,forget]
      exact v.projects }
  have killed : q g.val=1 := (QuotientGroup.eq_one_iff _).mpr hg.2
  have eq : v.finiteWall q=v'.finiteWall q := by
    apply congrArg (Quot.mk (opposite (finiteCover X q)))
    apply Subtype.ext
    have qw (z : sites X o) : q (g • z : sites X o).val=q z.val := by
      change q (g.val*z.val)=q z.val
      rw [map_mul,killed,one_mul]
    exact Prod.ext rfl (Prod.ext (Prod.ext (forget _).symm (qw _).symm)
      (Prod.ext (forget _).symm (congrArg (fun s => s*q (gen E a)) (qw _).symm)))
  have samePhysical : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk v.initial.val :=
    eq_of_heq (Sigma.mk.inj_iff.mp (physicalU.trans physicalV.symm)).2
  have same := (same_physical_wall_gives_same_finite_wall X q o u v samePhysical).trans eq
  have close : (metric X o).d u.initial v'.initial≤R := by
    change (metric X o).d u.initial (g • v.initial)≤R
    rwa [readU,readV]
  have actual := voltage_spread_separates_near_walls X o q R wide a u v' close same
  have wallFixed : g • d.physicalWall=d.physicalWall := by
    calc
      _ = g • v.physicalWall := congrArg (g • ·) physicalV.symm
      _ = v'.physicalWall := rfl
      _ = u.physicalWall := (congrArg (Sigma.mk a) actual).symm
      _ = _ := physicalU
  have owns (x : sites X o) (hx : x∈B) : g • x∈B := by
    have move := deck_wall_at_origin X o g a x
    have asWall : (⟨a,QuotientGroup.mk x.val⟩ : PhysicalWall E)=d.physicalWall :=
      congrArg (Sigma.mk a) hx
    have eq := move.symm.trans ((congrArg (g • ·) asWall).trans wallFixed)
    exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  have inverse : g⁻¹ • d.physicalWall=d.physicalWall :=
    (MulAction.stabilizer (loops X o) d.physicalWall).inv_mem
      (show g∈MulAction.stabilizer (loops X o) d.physicalWall from wallFixed)
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact owns z hz
  · intro z hz
    have asWall : (⟨a,QuotientGroup.mk z.val⟩ : PhysicalWall E)=d.physicalWall :=
      congrArg (Sigma.mk a) hz
    have read := (deck_wall_at_origin X o g⁻¹ a z).symm.trans
      ((congrArg (g⁻¹ • ·) asWall).trans inverse)
    exact ⟨g⁻¹ • z,eq_of_heq (Sigma.mk.inj_iff.mp read).2,smul_inv_smul g z⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_normal_artin_kernel_for_short_deck_displacement
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_normal_artin_kernel_for_wall_banks
