import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedWallProjectionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.SameFiberWallCover
import WellNestedWordProblem.MalnormalSpecialQuotients.OutsideCoarseNarrowness
import WellNestedWordProblem.MalnormalSpecialQuotients.ProtectedWallSeparability
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformMalnormalOverlap

/-! A finite based cover gives trivial wall projection between
the preferred elevation and every other elevation of a malnormal
convex carrier in the finite local model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {G W : Type} [Group G] [MulAction G W] {D : Distance W}

theorem finite_orbit_bank_has_uniform_distance_to_orbit
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (P : Subgroup G) (A : Set W) (b : W) (bank : HasOrbitBank P A) :
    ∃ R : ℕ, ∀ x∈A, ∃ h∈P, D.d x (h • b)≤R := by
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  let _ : Fintype I := Fintype.ofFinite I
  refine ⟨(Finset.univ : Finset I).sup (fun i => D.d (u i) b),?_⟩
  intro x hx
  obtain ⟨i,g,rfl⟩ := read.symm ▸ hx
  exact ⟨g.val,g.property,(iso g.val (u i) b).trans_le
    (Finset.le_sup (f := fun i => D.d (u i) b) (Finset.mem_univ i))⟩

end

namespace ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T L V : Type} [GroupLaw G] [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTAllBasedWallProjections : MulAction (loops X o) (sites X o) := Development.deck X o

omit [GroupLaw G] [Finite V] in
theorem deck_malnormal_of_almost_malnormal (P : Subgroup (loops X o))
    (almost : ∀ g : loops X o, Infinite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) → g∈P) :
    ∀ g∉P, P⊓P.map (MulAut.conj g).toMonoidHom=⊥ := by
  intro g hg
  let S := P⊓P.map (MulAut.conj g).toMonoidHom
  have finite_ : ¬ Infinite S := fun many => hg (almost g many)
  let _ : Finite S := not_infinite_iff_finite.mp finite_
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  obtain ⟨n,pos,power⟩ := (isOfFinOrder_of_finite (⟨h,hh⟩ : S)).exists_pow_eq_one
  apply (loops X o).subtype_injective
  exact (Artin.good_artin L E).2 h.val (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,pos,congrArg ((loops X o).subtype ∘ S.subtype) power⟩)

include e in
theorem finite_based_cover_kills_all_distinct_wall_projections
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A)
    (b : sites X o) (hb : b∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (almost : ∀ g : loops X o,
      let P := MulAction.stabilizer (loops X o) A
      Infinite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) → g∈P)
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ J : Subgroup (Artin E), J.FiniteIndex ∧ J≤given.toSubgroup ∧
      (∀ g∈J.comap (loops X o).subtype, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A) ∧
      ∀ g : loops X o, (∀ k∈J.comap (loops X o).subtype, (k*g) • A≠A) →
        let s := cosetSheetBase J
        let Y := actionCover X (Artin E⧸J)
        ∀ x∈A, ∀ H : Subgroup (Artin E),
          (∀ h∈H, (∃ y∈A, y.val=x.val*h) ∧
            Path (CutLocal.cut Y (actionCarrierWalls X o s (g • A))ᶜ)
              (actionPoint X o s x) h (actionPoint X o s x)) → H=⊥ := by
  let f := MonoidHom.id (loops X o)
  let P := MulAction.stabilizer (loops X o) A
  let R := Fintype.card L*(11*K)
  have isometric := deck_action_by_hom_isometric X o f
  have free := deck_action_by_hom_free X o f (fun _ _ h => h)
  have sep := convex_carrier_separation_of_marked_action (metric X o) e
    (convex_carrier_products_separable_in_special_model X o e m C K hyp geo symm ir)
  obtain ⟨M,overlap⟩ := uniform_neighborhood_overlap_of_malnormal_bank isometric
    (developed_metric_proper X o) free P A bank K (deck_malnormal_of_almost_malnormal X o P almost)
  let wide := max (2*R) (4*max K M)
  obtain ⟨N₁,low₁,kills⟩ := projected_loop_subgroups_trivial_in_narrow_coset_covers X o wide ir given
  obtain ⟨N₀,low₀,N,ndx,below,_,short,safe,I,idx,label,d,models,reps⟩ :=
    prepare_coarse_cover_for_wall_projection X o K geo sep A cv b hb bank R le_rfl N₁
  let _ : N.FiniteIndex := ndx
  let _ : Finite I := idx
  obtain ⟨W,near⟩ := finite_orbit_bank_has_uniform_distance_to_orbit isometric P A b bank
  have overlap' (g : loops X o) (hg : g∉(N : Set (loops X o))*(P : Set (loops X o))) :
      Shortcuts.OverlapBound (metric X o) A (g • A) K M :=
    overlap g (fun hp => hg (Set.mem_mul.mpr ⟨1,N.one_mem,g,hp,one_mul _⟩))
  obtain ⟨U,idxU,inU,retain,narrowOutside⟩ := outside_coarse_narrowness_in_protected_cover
    X o K M geo ir A cv b hb N overlap' label d reps W near
    (fun i j x y z => four_subgroups_of_protected_wall_contacts_separable X o e m C K hyp geo
      symm ir A cv ⟨b,hb⟩ bank N (d i) (d j) x y z)
  let _ : U.FiniteIndex := idxU
  obtain ⟨J,idxJ,ambient,deck,keep,narrowInside⟩ := finite_based_cover_for_same_coarse_narrowness
    X o K geo sep N N₀ below short R A cv b hb bank U inU retain safe label d models reps
  have small : J≤N₁.toSubgroup := ambient.trans low₀
  have coherent (g : loops X o) (hg : g∈J.comap (loops X o).subtype) (x : sites X o) (hx : x∈A)
      (y : sites X o) (hy : y∈A) (close : (metric X o).d x (g • y)≤1) : g • A=A :=
    safe g (inU (deck hg)) x hx y hy (close.trans (by omega))
  refine ⟨J,idxJ,small.trans low₁,coherent,?_⟩
  intro g distinct
  have narrow : NarrowActionWalls X o (cosetSheetBase J) wide
      (actionCarrierWalls X o (cosetSheetBase J) A∩actionCarrierWalls X o (cosetSheetBase J) (g • A)) := by
    by_cases inside : g∈(N : Set (loops X o))*(P : Set (loops X o))
    · obtain ⟨n,hn,p,hp,read⟩ := Set.mem_mul.mp inside
      have eq : g • A=n • A := by rw [←read,mul_smul,show p • A=A from hp]
      have other (k : loops X o) (hk : k∈J.comap (loops X o).subtype) : (k*n) • A≠A := by
        intro stop
        apply distinct k hk
        rw [mul_smul,eq,←mul_smul]
        exact stop
      have usingN := narrowInside n hn other
      rw [eq]
      intro u hu v hv
      obtain ⟨a,b',x,y,xread,yread,bound⟩ := usingN u hu v hv
      exact ⟨a,b',x,y,xread,yread,bound.trans (le_max_left ..)⟩
    · intro u hu v hv
      obtain ⟨a,b',x,y,xread,yread,bound⟩ := narrowOutside J idxJ deck keep g inside u hu v hv
      exact ⟨a,b',x,y,xread,yread,bound.trans (le_max_right ..)⟩
  exact kills J idxJ small A (g • A) cv narrow

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_cover_kills_all_distinct_wall_projections
