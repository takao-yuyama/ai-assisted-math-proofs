import WellNestedWordProblem.MalnormalSpecialQuotients.VoltageWallTracks
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRefinesDeckCover

/-! A finite voltage cover has trivial projected loop subgroups
for elevations in the separated coarse quotient fibres. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T → G}

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTTrivialCoarseWallProjection : MulAction (loops X o) (sites X o) := Development.deck X o

/-- One cover trivializes projected loop subgroups of the first carrier
that use only the wall labels of a second carrier belonging to a selected
coarse fibre. The subgroup is represented in the original Artin group. -/
theorem projected_loop_subgroups_trivial_in_coarse_fibers (m : Marking ev) (K C M : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) K) (hyper : Rips.FourPoint (metric X o) C)
    (model : FiniteSpecialModel G) (N₀ : FiniteIndexNormalSubgroup G)
    (A B : Set (sites X o)) (convexA : Convex (metric X o) A) (convexB : Convex (metric X o) B)
    (nonA : A.Nonempty) (nonB : B.Nonempty) (ir : ∀ a, ¬E a a)
    (rA rB : sites X o) (RA RB WB : ℕ)
    (nearA : ∀ x∈A, ∃ h ∈ MulAction.stabilizer (loops X o) A, (metric X o).d x (h•rA)≤RA)
    (nearB : ∀ x∈B, ∃ h ∈ MulAction.stabilizer (loops X o) B, (metric X o).d x (h•rB)≤RB)
    (qcB : IsQuasiconvex m ((MulAction.stabilizer (loops X o) B).comap e.toMonoidHom) WB)
    (bad : Set (G⧸N₀.toSubgroup))
    (stable : ∀ h : G, (e h)•A=A → ∀ c∈bad, (QuotientGroup.mk' N₀.toSubgroup) h*c∈bad)
    (overlap : ∀ g : G, (QuotientGroup.mk' N₀.toSubgroup) g∈bad →
      OverlapBound (metric X o) A ((e g)•B) C M)
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E), N.toSubgroup≤given.toSubgroup ∧
      let ρ := QuotientGroup.mk' N.toSubgroup
      ∀ g : G, (QuotientGroup.mk' N₀.toSubgroup) g∈bad →
      ∀ x∈A, ∀ H : Subgroup (Artin E),
      (∀ h∈H, (∃ y∈A, y.val=x.val*h) ∧
        Path (CutLocal.cut (finiteCover X ρ) (finiteCarrierWalls X o ρ ((e g)•B))ᶜ)
          (voltagePoint X o ρ x) h (voltagePoint X o ρ x)) →
      H=⊥ := by
  classical
  let R := Fintype.card L*((finite_ball E (2*max C M+1)).toFinset.card)
  let D := 2*(Fintype.card L*(R+2)+1)
  obtain ⟨Ng,refines,tests⟩ := uniform_fiber_separation_for_wall_pairs X o e m K C M D hyp hyper model N₀
    A B convexA convexB nonA nonB ir rA rB RA RB WB nearA nearB qcB bad stable overlap
  let P := Ng.toSubgroup.comap e.symm.toMonoidHom
  let Pn := FiniteIndexNormalSubgroup.ofSubgroup P
  obtain ⟨N,inc,restr⟩ := artin_cover_refines_finite_deck_cover X o Pn given
  refine ⟨N,inc,?_⟩
  dsimp only
  let ρ := QuotientGroup.mk' N.toSubgroup
  intro g bad_g x hx H hH
  let Y := finiteCover X ρ
  let B' := (e g)•B
  let cut := CutLocal.cut Y (finiteCarrierWalls X o ρ B')ᶜ
  have within (k : loops X o) (zero : ρ k.val=1) : e.symm k∈Ng.toSubgroup :=
    restr ((QuotientGroup.eq_one_iff k.val).mp zero)
  have bounded (z : H) : size E z.val≤Fintype.card L*(R+2) := by
    obtain ⟨⟨y,hy,atY⟩,lower⟩ := hH z.val z.property
    obtain ⟨v,read,reads⟩ := spell cut lower
    obtain ⟨w,eq,short,readCut⟩ := shorten cut reads
    have evaluate : eval E w=z.val := eq.trans read
    have matched := wall_matches_of_cut_reading X o ρ B' x w (voltagePoint X o ρ x) readCut
    have inside : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
        v.initial∈A → v.terminal∈A → (metric X o).d u.initial v.initial≤D →
        R < coordDist E a u.initial.val v.initial.val →
        ImagesDisjoint Ng
          (markedContact X o e u.physicalWall B ∩ {a | (QuotientGroup.mk' N₀.toSubgroup) a=(QuotientGroup.mk' N₀.toSubgroup) g})
          (markedContact X o e v.physicalWall B ∩ {a | (QuotientGroup.mk' N₀.toSubgroup) a=(QuotientGroup.mk' N₀.toSubgroup) g}) := by
      intro a u v u₀ u₁ v₀ v₁ close far
      exact tests a u.initial v.initial u₀ close (u.wall_cuts u₀ u₁) (v.wall_cuts v₀ v₁) far _ bad_g
    have len := length_le_of_separated_wall_matches X o e ρ N₀ Ng refines within A B convexA R g
      inside x y hx hy w (by rw [evaluate,atY]) short matched
    rw [←evaluate,size_eq E w short]
    exact len
  let _ : Finite H := (finite_ball E (Fintype.card L*(R+2))).subset (fun z mem => bounded ⟨z,mem⟩) |>.to_subtype
  rw [Subgroup.eq_bot_iff_forall]
  intro z mem
  obtain ⟨n,pos,eq⟩ := (isOfFinOrder_of_finite (⟨z,mem⟩ : H)).exists_pow_eq_one
  exact (Artin.good_artin L E).2 z (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.projected_loop_subgroups_trivial_in_coarse_fibers
