import WellNestedWordProblem.MalnormalSpecialQuotients.ProtectedWallContacts
import WellNestedWordProblem.MalnormalSpecialQuotients.NearSharedWallOrigins
import WellNestedWordProblem.MalnormalSpecialQuotients.NarrowBasedCoverProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.SeparatedWallContacts

/-! In each chosen coarse fibre with bounded overlap, the wall
contacts of a second carrier have near representatives after a
based refinement that preserves the first carrier subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V I : Type} [Fintype L] [Finite V] [Finite I] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTOutsideCoarseNarrowness : MulAction (loops X o) (sites X o) := Development.deck X o

theorem protected_narrowness_in_bounded_coarse_fibers
    (C M : ℕ) (hyp : Rips.FourPoint (metric X o) C) (ir : ∀ a, ¬E a a)
    (A B : Set (sites X o)) (cv : Convex (metric X o) A) (cvB : Convex (metric X o) B)
    (a₀ b : sites X o) (ha : a₀∈A) (hb : b∈B)
    (N : Subgroup (loops X o)) [N.FiniteIndex]
    (bad : Set (loops X o⧸N.normalCore))
    (overlap : ∀ g : loops X o, (QuotientGroup.mk' N.normalCore) g∈bad →
      OverlapBound (metric X o) A (g • B) C M)
    (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
    (rep : ∀ (a : L) (u : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
      ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧
        k • (d i).physicalWall=u.physicalWall)
    (R : ℕ) (near : ∀ x∈B, ∃ h∈MulAction.stabilizer (loops X o) B, (metric X o).d x (h • b)≤R)
    (sep : ∀ i j (x y z : loops X o), SubsetSeparable
      (((MulAction.stabilizer (loops X o) (d i).physicalWall⊓N.normalCore).map (MulAut.conj x).toMonoidHom :
        Set (loops X o))*
        (((MulAction.stabilizer (loops X o) A⊓N⊓N.normalCore : Subgroup (loops X o)) : Set (loops X o))*
        (((MulAction.stabilizer (loops X o) (d j).physicalWall⊓N.normalCore).map (MulAut.conj y).toMonoidHom :
          Set (loops X o))*
        ((MulAction.stabilizer (loops X o) B⊓N.normalCore).map (MulAut.conj z).toMonoidHom :
          Set (loops X o)))))) :
    ∃ U : Subgroup (loops X o), U.FiniteIndex ∧ U≤N ∧ MulAction.stabilizer (loops X o) A⊓N≤U ∧
      ∀ J : Subgroup (Artin E), J.FiniteIndex → J.comap (loops X o).subtype≤U →
      MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype →
      ∀ g : loops X o, (QuotientGroup.mk' N.normalCore) g∈bad →
        NarrowActionWalls X o (cosetSheetBase J) (4*max C M)
          (actionCarrierWalls X o (cosetSheetBase J) A∩actionCarrierWalls X o (cosetSheetBase J) (g • B)) := by
  let Q := MulAction.stabilizer (loops X o) A
  let P := Q⊓N
  let D := FiniteIndexNormalSubgroup.ofSubgroup N.normalCore
  let qD := QuotientGroup.mk' D.toSubgroup
  let w (i : I) := (d i).physicalWall
  obtain ⟨T,below,prevents⟩ := finite_refinement_for_protected_wall_contacts X o D B cvB ir b R near P w sep
  let q := QuotientGroup.mk' T.toSubgroup
  let U := N⊓saturation P T
  let π := QuotientGroup.map T.toSubgroup D.toSubgroup (MonoidHom.id _) (fun _ h => below h)
  let F (i : I) (c : loops X o ⧸ D.toSubgroup) := protectedWallContacts X o P (w i) B∩{a | qD a=c}
  refine ⟨U,inferInstance,inf_le_left,le_inf inf_le_right (subgroup_le_saturation P T),?_⟩
  intro J index smaller keeps g outside
  let s := cosetSheetBase J
  let K := J.comap (loops X o).subtype
  have realize (W : Hyperplane (actionCover X (Artin E⧸J)))
      (hit : W∈actionCarrierWalls X o s A∩actionCarrierWalls X o s (g • B)) :
      ∃ (i : I) (h : loops X o), wallCuts (w i) A ∧ (d i).actionWall s=W ∧ h∈F i (qD g) ∧ q h=q g := by
    obtain ⟨⟨a,u,u₀,u₁,readU⟩,a',v,v₀,v₁,readV⟩ := hit
    obtain ⟨i,p,hp,moves⟩ := rep a u u₀ u₁
    have color : label i=a := congrArg Sigma.fst moves
    subst a
    have inA : wallCuts (w i) A := by
      apply (wall_cuts_deck_translate X o p (w i) A).mp
      rw [show p • A=A from hp.1]
      change wallCuts (p • (d i).physicalWall) A
      exact moves.symm ▸ u.wall_cuts u₀ u₁
    have same : (d i).actionWall s=W :=
      ((coset_wall_eq_iff_deck_translate J (d i) u).mpr ⟨p,keeps hp,moves⟩).trans readU
    have color' : a'=label i := congrArg (DoubleDot.color (actionCover X (Artin E⧸J))) (readV.trans same.symm)
    subst a'
    obtain ⟨k,hk,readK⟩ := (coset_wall_eq_iff_deck_translate J (d i) v).mp (same.trans readV.symm)
    obtain ⟨n,hn,qread⟩ := saturation_same_class (smaller (show k∈K from hk)).2
    let h := n*(k⁻¹*g)
    have eq₁ : q k=q n := qread
    have eq₂ : q h=q g := by dsimp only [h]; rw [map_mul,map_mul,map_inv,←eq₁,mul_inv_cancel_left]
    have here : wallCuts (w i) ((k⁻¹*g) • B) := by
      apply (wall_cuts_deck_translate X o k (w i) _).mp
      rw [←mul_smul,mul_inv_cancel_left]
      change wallCuts (k • (d i).physicalWall) (g • B)
      exact readK.symm ▸ v.wall_cuts v₀ v₁
    exact ⟨i,h,inA,same,⟨(mem_protectedWallContacts_iff X o P (w i) B h).mpr
      ⟨n,hn,by rw [mul_smul]; exact (wall_cuts_deck_translate X o n (w i) _).mpr here⟩,
      congrArg π eq₂⟩,eq₂⟩
  intro W hW W' hW'
  obtain ⟨i,x,iA,iRead,hx,xread⟩ := realize W hW
  obtain ⟨j,y,jA,jRead,hy,yread⟩ := realize W' hW'
  have common : ∃ z, z∈F i (qD g) ∧ z∈F j (qD g) := by
    by_contra miss
    have disj : Disjoint (F i (qD g)) (F j (qD g)) :=
      Set.disjoint_left.mpr (fun z iz jz => miss ⟨z,iz,jz⟩)
    exact prevents i j (qD g) disj x hx y hy (xread.trans yread.symm)
  obtain ⟨z,zi,zj⟩ := common
  obtain ⟨r,hr,rar⟩ := (mem_protectedWallContacts_iff X o P (w i) B z).mp zi.1
  obtain ⟨t,ht,tar⟩ := (mem_protectedWallContacts_iff X o P (w j) B z).mp zj.1
  have moved g (hg : g∈P) w (here : wallCuts w A) : wallCuts (g • w) A := by
    rw [←show g • A=A from hg.1]
    exact (wall_cuts_deck_translate X o g _ _).mpr here
  have cvZ := convex_translate_carrier X o B cvB z
  obtain ⟨p,choose_⟩ := shared_walls_have_near_origins X o C M hyp ir A (z • B)
    ⟨a₀,ha⟩ ⟨z • b,Set.smul_mem_smul_set hb⟩ cv cvZ (overlap z (zi.2.symm ▸ outside))
  obtain ⟨u,hu,nearU⟩ := choose_ (r • w i) (moved r hr (w i) iA) rar
  obtain ⟨v,hv,nearV⟩ := choose_ (t • w j) (moved t ht (w j) jA) tar
  have readU : u.actionWall s=W :=
    ((coset_wall_eq_iff_deck_translate J (d i) u).mpr ⟨r,keeps hr,hu.symm⟩).symm.trans iRead
  have readV : v.actionWall s=W' :=
    ((coset_wall_eq_iff_deck_translate J (d j) v).mpr ⟨t,keeps ht,hv.symm⟩).symm.trans jRead
  let D' := metric X o
  refine ⟨label i,label j,u,v,readU,readV,?_⟩
  have step := D'.triangle u.initial p v.initial
  rw [D'.symm u.initial p] at step
  exact step.trans (by simpa only [show 4*max C M=2*max C M+2*max C M by omega]
    using Nat.add_le_add nearU nearV)

theorem outside_coarse_narrowness_in_protected_cover
    (C M : ℕ) (hyp : Rips.FourPoint (metric X o) C) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A) (b : sites X o) (hb : b∈A)
    (N : Subgroup (loops X o)) [N.FiniteIndex]
    (overlap : ∀ g∉(N : Set (loops X o))*(MulAction.stabilizer (loops X o) A : Set (loops X o)),
      OverlapBound (metric X o) A (g • A) C M)
    (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
    (rep : ∀ (a : L) (u : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
      ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧
        k • (d i).physicalWall=u.physicalWall)
    (R : ℕ) (near : ∀ x∈A, ∃ h∈MulAction.stabilizer (loops X o) A, (metric X o).d x (h • b)≤R)
    (sep : ∀ i j (x y z : loops X o), SubsetSeparable
      (((MulAction.stabilizer (loops X o) (d i).physicalWall⊓N.normalCore).map (MulAut.conj x).toMonoidHom :
        Set (loops X o))*
        (((MulAction.stabilizer (loops X o) A⊓N⊓N.normalCore : Subgroup (loops X o)) : Set (loops X o))*
        (((MulAction.stabilizer (loops X o) (d j).physicalWall⊓N.normalCore).map (MulAut.conj y).toMonoidHom :
          Set (loops X o))*
        ((MulAction.stabilizer (loops X o) A⊓N.normalCore).map (MulAut.conj z).toMonoidHom :
          Set (loops X o)))))) :
    ∃ U : Subgroup (loops X o), U.FiniteIndex ∧ U≤N ∧ MulAction.stabilizer (loops X o) A⊓N≤U ∧
      ∀ J : Subgroup (Artin E), J.FiniteIndex → J.comap (loops X o).subtype≤U →
      MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype →
      ∀ g∉(N : Set (loops X o))*(MulAction.stabilizer (loops X o) A : Set (loops X o)),
        NarrowActionWalls X o (cosetSheetBase J) (4*max C M)
          (actionCarrierWalls X o (cosetSheetBase J) A∩actionCarrierWalls X o (cosetSheetBase J) (g • A)) := by
  let Q := MulAction.stabilizer (loops X o) A
  let q := QuotientGroup.mk' N.normalCore
  let bad := q '' {g | g∉(N : Set (loops X o))*(Q : Set (loops X o))}
  have bound (g : loops X o) (h : q g∈bad) : OverlapBound (metric X o) A (g • A) C M := by
    obtain ⟨x,outside,same⟩ := h
    apply overlap g
    intro hit
    obtain ⟨n,hn,p,hp,on⟩ := Set.mem_mul.mp hit
    have zero : q (x*g⁻¹)=1 := by rw [map_mul,map_inv,same,mul_inv_cancel]
    have move : x*g⁻¹∈N := N.normalCore_le ((QuotientGroup.eq_one_iff _).mp zero)
    exact outside (Set.mem_mul.mpr ⟨x*g⁻¹*n,N.mul_mem move hn,p,hp,
      by rw [mul_assoc,on,inv_mul_cancel_right]⟩)
  obtain ⟨U,index,below,keep,checks⟩ :=
    protected_narrowness_in_bounded_coarse_fibers X o C M hyp ir A A cv cv b b hb hb
      N bad bound label d rep R near sep
  refine ⟨U,index,below,keep,?_⟩
  intro J idx inc back g hg
  exact checks J idx inc back g ⟨g,hg,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.protected_narrowness_in_bounded_coarse_fibers
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.outside_coarse_narrowness_in_protected_cover
