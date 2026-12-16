import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionThickenedTargetWall
import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionExtendsCut

/-! A side assignment in a hyperbolic local development extends,
by canonical retraction, across a convex carrier with a
cocompact stabilizer. The extension preserves the old sides
outside the chosen thickened carrier. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open scoped Pointwise
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {L V A : Type} [Finite V] [Fintype L] [Group A] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupPulledStabilizer_wNMSQTQuasiconvexWallExtension : MulAction (pulledStabilizer X o) (Artin E) where
  smul h g := h.val*g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc h.val k.val g
local instance instMulActionSubtypeArtinMemSubgroupLoops_wNMSQTQuasiconvexWallExtension : MulAction (loops X o) (Artin E) where
  smul h g := h.val*g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc h.val k.val g

private theorem inhabited_orbit_bank_closed {G W : Type} [Group G] [MulAction G W]
    {P : Subgroup G} {S : Set W} (bank : HasOrbitBank P S) {g : G} (belongs : g∈P)
    (x : W) : g • x∈S ↔ x∈S := by
  obtain ⟨I,_,u,eq⟩ := bank
  rw [←eq]
  constructor
  · intro hx
    have next := orbit_bank_stable P u ⟨g⁻¹,P.inv_mem belongs⟩ hx
    rwa [inv_smul_smul] at next
  · exact orbit_bank_stable P u ⟨g,belongs⟩

omit [Fintype L] in
private theorem invariant_value_of_convex_reading (S : Set (Artin E))
    (cv : ArtinHull.Convex S) (ir : ∀ a, ¬E a a)
    (q : S) (f : S→S) (reading : S→S→A) (value : S→A)
    (atQ : value (f q)=value q)
    (preserves : ∀ {x y : S}, Step E x.val y.val → Step E (f x).val (f y).val)
    (same : ∀ {x y : S}, Step E x.val y.val → reading (f x) (f y)=reading x y)
    (along : ∀ x y : S, Step E x.val y.val → value y=value x*reading x y) :
    ∀ v : S, value (f v)=value v := by
  let Z := ArtinHull.local_ S cv ir
  have next {x y : S} (e : Step E x.val y.val) (equal : value (f x)=value x) :
      value (f y)=value y := by rw [along _ _ (preserves e),along _ _ e,equal,same e]
  have pathEq {v : S} {g : Artin E} (p : Path Z q g v) : value (f v)=value v := by
    induction p with
    | nil => exact atQ
    | plus a _ e ih => exact next ⟨(a,true),e⟩ ih
    | minus a _ e ih => exact next (step_symm E ⟨(a,true),e⟩) ih
  intro v
  obtain ⟨_,path⟩ := ArtinHull.connected S cv ir q v
  exact pathEq path

/-- Extend the side assignment while retaining a cocompact
thickened support in the original development and the exact
intersection of the extended deck with the original loop group
whenever the selected completion deck contains the wall group. -/
private theorem quasiconvex_wall_extension_data
    (ir : ∀ a, ¬E a a) (symm : ∀ a b, E a b → E b a)
    (H : Subgroup (Artin E)) (inc : H≤loops X o)
    (C Q R : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (qc : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q)
    (D : Set (Artin E)) (near : ∀ d∈D, ∃ h∈H, dist E d h≤R)
    (side : Artin E→A)
    (constant : ∀ {x y : Artin E}, Step E x y → x∈sites X o → y∈sites X o →
      x∉D → y∉D → side x=side y)
    (stable : ∀ h∈H, ∀ x∈sites X o, side (h*x)=side x)
    (S : Set (Artin E)) (cvS : ArtinHull.Convex S) (includes : sites X o⊆S)
    (P : Subgroup (pulledStabilizer X o)) (source : HasOrbitBank P S) :
    ∃ (T B : Set (Artin E)) (K : Subgroup (pulledStabilizer X o)) (extended : S→A),
      T⊆sites X o ∧ 1∈B ∧ B⊆S ∧ ArtinHull.Convex B ∧ K≤P ∧ HasOrbitBank K B ∧
      (∀ x : S, x.val∈sites X o → x.val∉T → extended x=side x.val) ∧
      (∀ x y : S, Step E x.val y.val → x.val∉B → y.val∉B → extended x=extended y) ∧
      (∀ k∈K, ∀ x y : S, y.val=k.val*x.val → extended y=extended x) ∧
      HasOrbitBank (H.comap (loops X o).subtype) T ∧
      (H.comap (loops X o).subtype≤P.comap (Subgroup.inclusion (loops_le X o)) →
        K.comap (Subgroup.inclusion (loops_le X o))=H.comap (loops X o).subtype) ∧
      T⊆B ∧ (∀ k∈K,k • B=B) ∧ ∀ k∈K,(retraction X o k).val∈H := by
  obtain ⟨M,bounded⟩ := developed_retraction_has_bounded_steps X o
  obtain ⟨T,insideT,oneT,cvT,bankT,thick⟩ :=
    thickened_target_wall_has_convex_orbit_bank X o H inc C Q R M hyp qc D near
  let q : ↥(sites X o∩T) := ⟨1,insideT oneT,oneT⟩
  let r := embeddedTrackPoint X o T q
  let J := trackComponent X (o,1) T ir cvT r
  let B := S∩J
  let H' := H.comap (loops X o).subtype
  let K := preimageDeck X o P H'⊓MulAction.stabilizer (pulledStabilizer X o) B
  let root : S := ⟨1,includes q.property.1⟩
  obtain ⟨extended,old,avoid,markedOne,moves⟩ :=
    canonical_retraction_extends_cut X o ir T cvT symm D M bounded thick side constant S cvS includes q
  have rootMark : root.val∈J := ⟨r,rfl,1,.nil r⟩
  have rootB : root.val∈B := ⟨root.property,rootMark⟩
  have cvB : ArtinHull.Convex B := by
    rintro x ⟨xS,xJ⟩ y ⟨yS,yJ⟩ z interval
    exact ⟨cvS _ xS _ yS _ interval,track_component_convex X (o,1) T ir cvT r _ xJ _ yJ _ interval⟩
  refine ⟨T,B,K,extended,insideT,rootB,fun _ h => h.1,cvB,
    inf_le_left.trans inf_le_left,
    convex_preimage_component_orbit_bank X o ir T cvT P H' S source bankT r,old,?_,?_,bankT,?_,?_,
    fun _ hk=>hk.2,fun _ hk=>hk.1.2⟩
  · exact fun x y e hx hy => avoid x y e (fun s => hx ⟨x.property,s⟩) (fun s => hy ⟨y.property,s⟩)
  · intro k hk x y xy
    let f (v : S) : S :=
      ⟨k.val*v.val,(inhabited_orbit_bank_closed source hk.1.1 v.val).mpr v.property⟩
    have out : y=f x := Subtype.ext xy
    subst y
    let inT (v : S) := landsIn X (o,1) T v.val
    let mark (v : S) := v.val∈J
    let read (x : S) := side (developedRetraction X o x.val)
    let charge := cutCharge inT mark read
    have eigen (v : S) : developedRetraction X o (f v).val=
        (retraction X o k).val*developedRetraction X o v.val :=
      developed_retraction_equivariant X o k v.val
    have inT_invariant (v : S) : inT (f v)↔inT v := by
      change developedRetraction X o (f v).val∈T↔developedRetraction X o v.val∈T
      rw [eigen]
      exact inhabited_orbit_bank_closed bankT hk.1.2 _
    have mark_invariant (v : S) : mark (f v)↔mark v := by
      have preserves : k • B=B := hk.2
      have eq : (f v).val∈B ↔ v.val∈B := by
        constructor
        · intro h
          have pre : (f v).val∈k • B := preserves.symm ▸ h
          obtain ⟨w,hw,eq⟩ := pre
          have reads : k.val*w=k.val*v.val := eq
          exact (mul_left_cancel reads) ▸ hw
        · intro h
          exact preserves ▸ Set.smul_mem_smul_set h
      exact ⟨fun h => (eq.mp ⟨(f v).property,h⟩).2,fun h => (eq.mpr ⟨v.property,h⟩).2⟩
    have read_invariant (v : S) : read (f v)=read v :=
      (congrArg side (eigen v)).trans (stable (retraction X o k).val hk.1.2 _
        (developed_retraction_in_original_sites X o v.val))
    have same {x y : S} (_ : Step E x.val y.val) : charge (f x) (f y)=charge x y := by
      classical
      simp only [charge,cutCharge,inT_invariant,mark_invariant,read_invariant]
    have fRoot : mark (f root) := (mark_invariant root).mpr rootMark
    have bases : extended (f root)=extended root := (markedOne _ fRoot).trans (markedOne _ rootMark).symm
    have moved {x y : S} (e : Step E x.val y.val) : Step E (f x).val (f y).val := by
      obtain ⟨d,eq⟩ := e
      exact ⟨d,by change k.val*y.val=k.val*x.val*letter E d; rw [eq,mul_assoc]⟩
    exact invariant_value_of_convex_reading S cvS ir root f charge extended bases moved same moves x
  · intro contain
    let j := Subgroup.inclusion (loops_le X o)
    have fixes (h : loops X o) : retraction X o (j h)=h := by
      apply Subtype.ext
      change (travel X h.val (o,1)).2=h.val
      rw [original_travel X h.property,one_mul]
    ext h
    change j h∈K ↔ h∈H'
    constructor
    · intro hk
      have lands : retraction X o (j h)∈H' := hk.1.2
      rwa [fixes] at lands
    · intro hh
      have inSites : h.val∈sites X o := ⟨o,h.property⟩
      have inT : h.val∈T := by
        have here := (inhabited_orbit_bank_closed bankT hh 1).mpr oneT
        change h.val*1∈T at here
        simpa only [mul_one] using here
      have inB : h.val∈B :=
        ⟨includes inSites,embedded_carrier_in_track_component X o ir T cvT q ⟨inSites,inT⟩⟩
      have deck : j h∈preimageDeck X o P H' := ⟨contain hh,by change retraction X o (j h)∈H'; rwa [fixes]⟩
      refine ⟨deck,?_⟩
      change j h • B=B
      apply preimage_deck_preserves_component_at_point X o ir T cvT P H' S source bankT r (j h) deck 1 rootB
      change h.val*1∈B
      simpa only [mul_one] using inB

  · intro x hx
    have site := insideT hx
    exact ⟨includes site,embedded_carrier_in_track_component X o ir T cvT q ⟨site,hx⟩⟩

/-- Extend a side assignment with controlled support and record
the precise trace of the extension subgroup on the old carrier. -/
theorem quasiconvex_wall_extension_with_track_control
    (ir : ∀ a, ¬E a a) (symm : ∀ a b, E a b → E b a)
    (H : Subgroup (Artin E)) (inc : H≤loops X o)
    (C Q R : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (qc : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q)
    (D : Set (Artin E)) (near : ∀ d∈D, ∃ h∈H, dist E d h≤R)
    (side : Artin E→A)
    (constant : ∀ {x y : Artin E}, Step E x y → x∈sites X o → y∈sites X o →
      x∉D → y∉D → side x=side y)
    (stable : ∀ h∈H, ∀ x∈sites X o, side (h*x)=side x)
    (S : Set (Artin E)) (cvS : ArtinHull.Convex S) (includes : sites X o⊆S)
    (P : Subgroup (pulledStabilizer X o)) (source : HasOrbitBank P S) :
    ∃ (T B : Set (Artin E)) (K : Subgroup (pulledStabilizer X o)) (extended : S→A),
      T⊆sites X o ∧ 1∈B ∧ B⊆S ∧ ArtinHull.Convex B ∧ K≤P ∧ HasOrbitBank K B ∧
      (∀ x : S, x.val∈sites X o → x.val∉T → extended x=side x.val) ∧
      (∀ x y : S, Step E x.val y.val → x.val∉B → y.val∉B → extended x=extended y) ∧
      (∀ k∈K, ∀ x y : S, y.val=k.val*x.val → extended y=extended x) ∧
      HasOrbitBank (H.comap (loops X o).subtype) T ∧
      (H.comap (loops X o).subtype≤P.comap (Subgroup.inclusion (loops_le X o)) →
        K.comap (Subgroup.inclusion (loops_le X o))=H.comap (loops X o).subtype) := by
  obtain ⟨T,B,K,extended,inT,b,inside,cv,le,bank,read,avoid,move,tracks,deck,_,_,_⟩ :=
    quasiconvex_wall_extension_data X o ir symm H inc C Q R hyp qc D near side constant stable S cvS includes P source
  exact ⟨T,B,K,extended,inT,b,inside,cv,le,bank,read,avoid,move,tracks,deck⟩

/-- Restore the original signs on the marked component while
retaining cocompact support and the exact boundary subgroup. -/
theorem quasiconvex_wall_extension_exact_on_original_sites
    (ir : ∀ a, ¬E a a) (symm : ∀ a b, E a b → E b a)
    (H : Subgroup (Artin E)) (inc : H≤loops X o)
    (C Q R : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (qc : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q)
    (D : Set (Artin E)) (near : ∀ d∈D, ∃ h∈H, dist E d h≤R)
    (side : Artin E→A)
    (constant : ∀ {x y : Artin E}, Step E x y → x∈sites X o → y∈sites X o →
      x∉D → y∉D → side x=side y)
    (stable : ∀ h∈H, ∀ x∈sites X o, side (h*x)=side x)
    (S : Set (Artin E)) (cvS : ArtinHull.Convex S) (includes : sites X o⊆S)
    (P : Subgroup (pulledStabilizer X o)) (source : HasOrbitBank P S) :
    ∃ (B : Set (Artin E)) (K : Subgroup (pulledStabilizer X o)) (extended : S→A),
      1∈B ∧ B⊆S ∧ ArtinHull.Convex B ∧ K≤P ∧ HasOrbitBank K B ∧
      (∀ x : S, x.val∈sites X o → extended x=side x.val) ∧
      (∀ x y : S, Step E x.val y.val → x.val∉B → y.val∉B → extended x=extended y) ∧
      (∀ k∈K, ∀ x y : S, y.val=k.val*x.val → extended y=extended x) ∧
      (H.comap (loops X o).subtype≤P.comap (Subgroup.inclusion (loops_le X o)) →
        K.comap (Subgroup.inclusion (loops_le X o))=H.comap (loops X o).subtype) := by
  classical
  obtain ⟨T,B,K,extended,_,b,inside,cv,le,bank,read,avoid,move,_,deck,patch,support,lands⟩ :=
    quasiconvex_wall_extension_data X o ir symm H inc C Q R hyp qc D near side constant stable S cvS includes P source
  let corrected (x : S) := if x.val∈B then side (developedRetraction X o x.val) else extended x
  refine ⟨B,K,corrected,b,inside,cv,le,bank,?_,?_,?_,deck⟩
  · intro x original
    by_cases atB : x.val∈B
    · simp only [corrected,ite_eq_left atB,developed_retraction_fixes_original_sites X o original]
    · exact (ite_eq_right atB).trans (read x original (fun atT=>atB (patch atT)))
  · intro x y edge outX outY
    simpa only [corrected,ite_eq_right outX,ite_eq_right outY] using avoid x y edge outX outY
  · intro k hk x y moveXY
    have fixed : k • B=B := support k hk
    have same : y.val∈B ↔ x.val∈B := by
      constructor
      · intro inY
        obtain ⟨v,hv,eq⟩ := fixed.symm ▸ inY
        have same : k.val*v=k.val*x.val := eq.trans moveXY
        exact mul_left_cancel same ▸ hv
      · intro inX
        have read : (k • x.val)∈k • B := Set.smul_mem_smul_set inX
        have eq : k • x.val=y.val := moveXY.symm
        exact eq ▸ fixed ▸ read
    by_cases atB : x.val∈B
    · rw [show corrected y=side (developedRetraction X o y.val) from ite_eq_left (same.mpr atB),
        show corrected x=side (developedRetraction X o x.val) from ite_eq_left atB,moveXY,
        developed_retraction_equivariant]
      exact stable _ (lands k hk) _ (developed_retraction_in_original_sites X o x.val)
    · simpa only [corrected,ite_eq_right atB,ite_eq_right (fun hy=>atB (same.mp hy))] using move k hk x y moveXY

/-- Extend a side assignment across a carrier with a quasiconvex
support and a cocompact action on that support. -/
theorem quasiconvex_wall_extension_in_development
    (ir : ∀ a, ¬E a a) (symm : ∀ a b, E a b → E b a)
    (H : Subgroup (Artin E)) (inc : H≤loops X o)
    (C Q R : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (qc : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q)
    (D : Set (Artin E)) (near : ∀ d∈D, ∃ h∈H, dist E d h≤R)
    (side : Artin E→A)
    (constant : ∀ {x y : Artin E}, Step E x y → x∈sites X o → y∈sites X o →
      x∉D → y∉D → side x=side y)
    (stable : ∀ h∈H, ∀ x∈sites X o, side (h*x)=side x)
    (S : Set (Artin E)) (cvS : ArtinHull.Convex S) (includes : sites X o⊆S)
    (P : Subgroup (pulledStabilizer X o)) (source : HasOrbitBank P S) :
    ∃ (T B : Set (Artin E)) (K : Subgroup (pulledStabilizer X o)) (extended : S→A),
      T⊆sites X o ∧ 1∈B ∧ B⊆S ∧ ArtinHull.Convex B ∧ K≤P ∧ HasOrbitBank K B ∧
      (∀ x : S, x.val∈sites X o → x.val∉T → extended x=side x.val) ∧
      (∀ x y : S, Step E x.val y.val → x.val∉B → y.val∉B → extended x=extended y) ∧
      ∀ k∈K, ∀ x y : S, y.val=k.val*x.val → extended y=extended x := by
  obtain ⟨T,B,K,extended,inside,base,within,convex,below,bank,reads,avoids,natural,_,_⟩ :=
    quasiconvex_wall_extension_with_track_control X o ir symm H inc C Q R hyp qc D near side constant
      stable S cvS includes P source
  exact ⟨T,B,K,extended,inside,base,within,convex,below,bank,reads,avoids,natural⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.quasiconvex_wall_extension_in_development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.quasiconvex_wall_extension_with_track_control

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.quasiconvex_wall_extension_exact_on_original_sites
