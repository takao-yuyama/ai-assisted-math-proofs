import WellNestedWordProblem.MalnormalSpecialQuotients.AllBasedWallProjections
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformMalnormalOverlap
import WellNestedWordProblem.MalnormalSpecialQuotients.OutsideCoarseNarrowness
import WellNestedWordProblem.MalnormalSpecialQuotients.ProtectedWallSeparability
import WellNestedWordProblem.MalnormalSpecialQuotients.PrescribedBoundaryCover
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedWallOrbitEmbedding

/-! One based cover for a selected member of a malnormal family.
It protects that carrier and kills projections from every other
elevation, including elevations from different members. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G T L V I : Type} [GroupLaw G] [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTBasedFamilyWallProjections : MulAction (loops X o) (sites X o) := Development.deck X o

omit [GroupLaw G] [Finite V] in
theorem finite_deck_subgroup_eq_bot (P : Subgroup (loops X o)) [Finite P] : P=⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  obtain ⟨n,pos,power⟩ := (isOfFinOrder_of_finite (⟨h,hh⟩ : P)).exists_pow_eq_one
  apply (loops X o).subtype_injective
  exact (Artin.good_artin L E).2 h.val (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,pos,congrArg ((loops X o).subtype ∘ P.subtype) power⟩)

omit [GroupLaw G] [Fintype L] in
def TrivialBasedWallProjection (J : Subgroup (Artin E)) [J.FiniteIndex]
    (A B : Set (sites X o)) : Prop :=
  let s := cosetSheetBase J
  let Y := actionCover X (Artin E⧸J)
  ∀ x∈A, ∀ H : Subgroup (Artin E),
    (∀ h∈H, (∃ y∈A, y.val=x.val*h) ∧
      Path (CutLocal.cut Y (actionCarrierWalls X o s B)ᶜ)
        (actionPoint X o s x) h (actionPoint X o s x)) → H=⊥

include e in
theorem finite_based_cover_realizes_deep_boundary_with_near_wall_control [Finite I]
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A)
    (b : sites X o) (hb : b∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (B : I→Set (sites X o)) (cvB : ∀ i, Convex (metric X o) (B i))
    (base : I→sites X o) (inBase : ∀ i, base i∈B i)
    (banks : ∀ i, HasOrbitBank (MulAction.stabilizer (loops X o) (B i)) (B i))
    (almost : ∀ g : loops X o,
      let P := MulAction.stabilizer (loops X o) A
      Infinite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) → g∈P)
    (mixed : ∀ i (g : loops X o),
      ¬ Infinite (MulAction.stabilizer (loops X o) A⊓
        (MulAction.stabilizer (loops X o) (B i)).map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)))
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    let P := MulAction.stabilizer (loops X o) A
    ∃ T₀ : FiniteIndexNormalSubgroup P, ∀ T : Subgroup P, T.FiniteIndex → T≤T₀.toSubgroup →
    ∃ J : Subgroup (Artin E), ∃ _ : J.FiniteIndex, J≤given.toSubgroup ∧
      (J.comap (loops X o).subtype).comap P.subtype=T ∧
      (∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A → v.initial∈Superconvex.neighborhood (metric X o) A 1 →
        u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
        ∃ g∈P⊓J.comap (loops X o).subtype, g • u.physicalWall=v.physicalWall) ∧
      (∀ g∈J.comap (loops X o).subtype, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A) ∧
      (∀ g : loops X o, (∀ k∈J.comap (loops X o).subtype, (k*g) • A≠A) →
        TrivialBasedWallProjection X o J A (g • A)) ∧
      (∀ i (g : loops X o), TrivialBasedWallProjection X o J A (g • B i)) := by
  classical
  let f := MonoidHom.id (loops X o)
  let P := MulAction.stabilizer (loops X o) A
  let Q (i : I) := MulAction.stabilizer (loops X o) (B i)
  let R := Fintype.card L*(11*K)
  have isometric := deck_action_by_hom_isometric X o f
  have free := deck_action_by_hom_free X o f (fun _ _ h => h)
  have sep := convex_carrier_separation_of_marked_action (metric X o) e
    (convex_carrier_products_separable_in_special_model X o e m C K hyp geo symm ir)
  obtain ⟨M,overlap⟩ := uniform_neighborhood_overlap_of_malnormal_bank isometric
    (developed_metric_proper X o) free P A bank K (deck_malnormal_of_almost_malnormal X o P almost)
  have bounds (i : I) : ∃ S : ℕ, ∀ g : loops X o, Shortcuts.OverlapBound (metric X o) A (g • B i) K S := by
    obtain ⟨S,test⟩ := uniform_neighborhood_overlap_of_malnormal_pair_banks isometric
      (developed_metric_proper X o) free P (Q i) A (B i) bank (banks i) K (fun _ => True)
      (fun _ _ _ _ _ _ => trivial) (fun g _ => by
        let _ : Finite ↥(P⊓(Q i).map (MulAut.conj g).toMonoidHom) := not_infinite_iff_finite.mp (mixed i g)
        exact finite_deck_subgroup_eq_bot X o _)
    exact ⟨S,fun g => test g trivial⟩
  choose S overlapMixed using bounds
  let _ : Fintype I := Fintype.ofFinite I
  let W := (Finset.univ : Finset I).sup S
  let wide := max (max (2*R) (4*max K M)) (4*max K W)
  obtain ⟨N₁,low₁,kills⟩ := projected_loop_subgroups_trivial_in_narrow_coset_covers X o wide ir given
  obtain ⟨N₀,low₀,short₀,safe₀,walls⟩ :=
    uniform_artin_cover_for_wall_projection X o K sep A cv b hb bank R N₁
  let Q₀ := N₀.toSubgroup.comap (loops X o).subtype
  let T₀ := N₀.comap ((loops X o).subtype.comp P.subtype)
  refine ⟨T₀,?_⟩
  intro T finiteT smallT
  let _ : T.FiniteIndex := finiteT
  have retract := convex_native_carrier_virtual_retract X o e m C K hyp geo ir A cv ⟨b,hb⟩ P bank
  obtain ⟨Q',fQ',qBelow,qExact⟩ := finite_cover_with_prescribed_retract_intersection P Q₀ retract T smallT
  let _ : Q'.FiniteIndex := fQ'
  obtain ⟨N,ndx,nBelow,retainCoarse,F,fF,label,d,models,reps⟩ := finite_coarse_family_of_wall_auxiliaries
    X o K geo sep A cv b hb bank Q'
    (fun g hg x hx y hy h => safe₀ g (qBelow hg) x hx y hy (h.trans (le_max_left ..)))
    (fun a u g hg => walls a u g (qBelow hg)) R le_rfl
  have below : N≤Q₀ := nBelow.trans qBelow
  have short (x : sites X o) (g : loops X o) (hg : g∈N) (h : (metric X o).d x (g • x)≤2) :
      g • x=x := short₀ x g (below hg) h
  have safe (g : loops X o) (hg : g∈N) (x : sites X o) (hx : x∈A) (y : sites X o) (hy : y∈A)
      (h : (metric X o).d x (g • y)≤2*R+1) : g • A=A :=
    safe₀ g (below hg) x hx y hy (h.trans (le_max_right ..))
  let _ : N.FiniteIndex := ndx
  let _ : Finite F := fF
  obtain ⟨rad,near⟩ := finite_orbit_bank_has_uniform_distance_to_orbit isometric P A b bank
  have overlap' (g : loops X o) (hg : g∉(N : Set (loops X o))*(P : Set (loops X o))) :
      Shortcuts.OverlapBound (metric X o) A (g • A) K M :=
    overlap g (fun hp => hg (Set.mem_mul.mpr ⟨1,N.one_mem,g,hp,one_mul _⟩))
  obtain ⟨U,idxU,inU,retain,narrowOutside⟩ := outside_coarse_narrowness_in_protected_cover
    X o K M geo ir A cv b hb N overlap' label d reps rad near
    (fun i j x y z => four_subgroups_of_protected_wall_contacts_separable X o e m C K hyp geo
      symm ir A cv ⟨b,hb⟩ bank N (d i) (d j) x y z)
  let _ : U.FiniteIndex := idxU
  have each (i : I) : ∃ T : Subgroup (loops X o), T.FiniteIndex ∧ T≤N ∧ P⊓N≤T ∧
      ∀ J : Subgroup (Artin E), J.FiniteIndex → J.comap (loops X o).subtype≤T →
        P⊓N≤J.comap (loops X o).subtype → ∀ g : loops X o,
          NarrowActionWalls X o (cosetSheetBase J) (4*max K (S i))
            (actionCarrierWalls X o (cosetSheetBase J) A∩actionCarrierWalls X o (cosetSheetBase J) (g • B i)) := by
    obtain ⟨r,nearB⟩ := finite_orbit_bank_has_uniform_distance_to_orbit isometric (Q i) (B i) (base i) (banks i)
    obtain ⟨T,ix,le,keep,test⟩ := protected_narrowness_in_bounded_coarse_fibers X o K (S i) geo ir
      A (B i) cv (cvB i) b (base i) hb (inBase i) N Set.univ (fun g _ => overlapMixed i g) label d reps r nearB
      (fun j k x y z => four_subgroups_of_mixed_wall_contacts_separable X o e m C K hyp geo symm ir
        A (B i) cv (cvB i) ⟨b,hb⟩ ⟨base i,inBase i⟩ bank (banks i) N (d j) (d k) x y z)
    exact ⟨T,ix,le,keep,fun J jix inside kept g => test J jix inside kept g (Set.mem_univ _)⟩
  choose V' ixV' withinV' keepV' narrowMixed using each
  let _ : ∀ i, (V' i).FiniteIndex := ixV'
  let allRefinements := ⨅ i, V' i
  let _ : allRefinements.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  let U' := U⊓allRefinements
  have retain' : P⊓N≤U' := le_inf retain (le_iInf keepV')
  obtain ⟨J,idxJ,ambient,deck,keep,narrowInside⟩ := finite_based_cover_for_same_coarse_narrowness
    X o K geo sep N N₀ below short R A cv b hb bank U' (inf_le_left.trans inU) retain' safe label d models reps
  have small : J≤N₁.toSubgroup := ambient.trans low₀
  have coherent (g : loops X o) (hg : g∈J.comap (loops X o).subtype) (x : sites X o) (hx : x∈A)
      (y : sites X o) (hy : y∈A) (close : (metric X o).d x (g • y)≤1) : g • A=A :=
    safe g (inU (deck hg).1) x hx y hy (close.trans (by omega))
  have inN : J.comap (loops X o).subtype≤N := (deck.trans inf_le_left).trans inU
  have exactTrace : (J.comap (loops X o).subtype).comap P.subtype=T := by
    ext p
    constructor
    · intro h
      have inside : p∈Q'.comap P.subtype := nBelow (inN h)
      rwa [qExact] at inside
    · intro h
      have inside : p∈Q'.comap P.subtype := qExact.symm ▸ h
      exact keep ⟨p.property,retainCoarse ⟨p.property,inside⟩⟩
  have wallOrbits (a : L) (u v : DevelopedEdge X o a) (hu : u.initial∈A) (hu' : u.terminal∈A)
      (hv : v.initial∈Superconvex.neighborhood (metric X o) A 1) (same : u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J)) :
      ∃ g∈P⊓J.comap (loops X o).subtype, g • u.physicalWall=v.physicalWall :=
    preferred_wall_orbits_for_edge_near_boundary X o A N R J inN keep label d
      (fun i => (models i).model) reps u v hu hu'
      (by
        obtain ⟨x,hx,nearV⟩ := hv
        exact ⟨x,hx,nearV.trans (by omega)⟩) same
  refine ⟨J,idxJ,small.trans low₁,exactTrace,wallOrbits,coherent,?_,?_⟩
  · intro g distinct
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
        exact ⟨a,b',x,y,xread,yread,bound.trans ((le_max_left ..).trans (le_max_left ..))⟩
      · intro u hu v hv
        obtain ⟨a,b',x,y,xread,yread,bound⟩ := narrowOutside J idxJ (deck.trans inf_le_left) keep g inside u hu v hv
        exact ⟨a,b',x,y,xread,yread,bound.trans ((le_max_right ..).trans (le_max_left ..))⟩
    exact kills J idxJ small A (g • A) cv narrow
  · intro i g
    apply kills J idxJ small A (g • B i) cv
    intro u hu v hv
    have toOne : J.comap (loops X o).subtype≤V' i := deck.trans (inf_le_right.trans (iInf_le V' i))
    obtain ⟨a,b',x,y,xread,yread,bound⟩ := narrowMixed i J idxJ toOne keep g u hu v hv
    have within : S i≤W := Finset.le_sup (f := S) (Finset.mem_univ i)
    exact ⟨a,b',x,y,xread,yread,bound.trans ((Nat.mul_le_mul_left 4
      (max_le_max (le_refl K) within)).trans (le_max_right ..))⟩

include e in
theorem finite_based_cover_realizes_deep_boundary_with_malnormal_family [Finite I]
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A)
    (b : sites X o) (hb : b∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (B : I→Set (sites X o)) (cvB : ∀ i, Convex (metric X o) (B i))
    (base : I→sites X o) (inBase : ∀ i, base i∈B i)
    (banks : ∀ i, HasOrbitBank (MulAction.stabilizer (loops X o) (B i)) (B i))
    (almost : ∀ g : loops X o,
      let P := MulAction.stabilizer (loops X o) A
      Infinite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) → g∈P)
    (mixed : ∀ i (g : loops X o),
      ¬ Infinite (MulAction.stabilizer (loops X o) A⊓
        (MulAction.stabilizer (loops X o) (B i)).map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)))
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    let P := MulAction.stabilizer (loops X o) A
    ∃ T₀ : FiniteIndexNormalSubgroup P, ∀ T : Subgroup P, T.FiniteIndex → T≤T₀.toSubgroup →
    ∃ J : Subgroup (Artin E), ∃ _ : J.FiniteIndex, J≤given.toSubgroup ∧
      (J.comap (loops X o).subtype).comap P.subtype=T ∧
      (∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A → v.initial∈A →
        u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
        ∃ g∈P⊓J.comap (loops X o).subtype, g • u.physicalWall=v.physicalWall) ∧
      (∀ g∈J.comap (loops X o).subtype, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A) ∧
      (∀ g : loops X o, (∀ k∈J.comap (loops X o).subtype, (k*g) • A≠A) →
        TrivialBasedWallProjection X o J A (g • A)) ∧
      (∀ i (g : loops X o), TrivialBasedWallProjection X o J A (g • B i)) := by
  obtain ⟨T₀,build⟩ := finite_based_cover_realizes_deep_boundary_with_near_wall_control X o e
    m C K hyp geo symm ir A cv b hb bank B cvB base inBase banks almost mixed given
  refine ⟨T₀,fun T idx deep => ?_⟩
  obtain ⟨J,idxJ,below,trace,walls,safe,self,other⟩ := build T idx deep
  refine ⟨J,idxJ,below,trace,?_,safe,self,other⟩
  intro a u v h₀ h₁ nearby same
  exact walls a u v h₀ h₁ ⟨v.initial,nearby,((metric X o).refl _).le.trans (Nat.zero_le _)⟩ same

include e in
theorem finite_based_cover_kills_malnormal_family_wall_projections [Finite I]
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A)
    (b : sites X o) (hb : b∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (B : I→Set (sites X o)) (cvB : ∀ i, Convex (metric X o) (B i))
    (base : I→sites X o) (inBase : ∀ i, base i∈B i)
    (banks : ∀ i, HasOrbitBank (MulAction.stabilizer (loops X o) (B i)) (B i))
    (almost : ∀ g : loops X o,
      let P := MulAction.stabilizer (loops X o) A
      Infinite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) → g∈P)
    (mixed : ∀ i (g : loops X o),
      ¬ Infinite (MulAction.stabilizer (loops X o) A⊓
        (MulAction.stabilizer (loops X o) (B i)).map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)))
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ J : Subgroup (Artin E), ∃ _ : J.FiniteIndex, J≤given.toSubgroup ∧
      (∀ g∈J.comap (loops X o).subtype, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A) ∧
      (∀ g : loops X o, (∀ k∈J.comap (loops X o).subtype, (k*g) • A≠A) →
        TrivialBasedWallProjection X o J A (g • A)) ∧
      (∀ i (g : loops X o), TrivialBasedWallProjection X o J A (g • B i)) := by
  obtain ⟨T₀,build⟩ := finite_based_cover_realizes_deep_boundary_with_malnormal_family X o e
    m C K hyp geo symm ir A cv b hb bank B cvB base inBase banks almost mixed given
  obtain ⟨J,idx,below,_,_,short,self,other⟩ := build T₀.toSubgroup inferInstance le_rfl
  exact ⟨J,idx,below,short,self,other⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_cover_realizes_deep_boundary_with_malnormal_family
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_cover_kills_malnormal_family_wall_projections

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_cover_realizes_deep_boundary_with_near_wall_control
