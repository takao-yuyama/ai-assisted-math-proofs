import WellNestedWordProblem.MalnormalSpecialQuotients.SpecialWedges
import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings

/-! Closed readings in a one-point union of local models are
the free product of the closed readings in the pieces.
A running path stays in its current piece until it visits
the common vertex, where it may continue in any piece. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open Monoid
set_option maxHeartbeats 3600000
noncomputable section

theorem coprod_factorwise_injective {I : Type} {A B : I→Type} [∀ i,Group (A i)] [∀ i,Group (B i)]
    (f : ∀ i,A i→*B i) (inj : ∀ i,Function.Injective (f i)) :
    Function.Injective (CoprodI.lift (fun i=>(CoprodI.of (i:=i)).comp (f i))) := by
  classical
  let phi : CoprodI A→*CoprodI B := CoprodI.lift (fun i=>(CoprodI.of (i:=i)).comp (f i))
  have mapped {i j : I} (w : CoprodI.NeWord A i j) :
      ∃ z : CoprodI.NeWord B i j,phi w.prod=z.prod := by
    induction w with
    | @singleton i a ne =>
      have nz : f i a≠1 := fun h=>ne ((inj i) (h.trans (map_one (f i)).symm))
      exact ⟨.singleton (f i a) nz,by simp [phi]⟩
    | append w ne z iw iz =>
      obtain ⟨w',hw⟩ := iw
      obtain ⟨z',hz⟩ := iz
      exact ⟨.append w' ne z',by rw [CoprodI.NeWord.append_prod,map_mul,hw,hz,CoprodI.NeWord.append_prod]⟩
  apply (injective_iff_map_eq_one phi).mpr
  intro g hg
  let w := CoprodI.Word.equiv g
  by_contra different
  have wne : w≠CoprodI.Word.empty := by
    intro h
    apply different
    rw [←CoprodI.Word.equiv.symm_apply_apply g,show CoprodI.Word.equiv g=CoprodI.Word.empty from h]
    exact CoprodI.Word.prod_empty
  obtain ⟨i,j,v,read⟩ := CoprodI.NeWord.of_word w wne
  obtain ⟨z,match_⟩ := mapped v
  have vprod : v.prod=g := by
    change CoprodI.Word.equiv.symm v.toWord=g
    rw [read]
    exact CoprodI.Word.equiv.symm_apply_apply g
  have one : z.prod=1 := match_.symm.trans (vprod ▸ hg)
  have wordOne : z.toWord=CoprodI.Word.empty := CoprodI.Word.equiv.symm.injective
    (one.trans CoprodI.Word.prod_empty.symm)
  exact z.toList_ne_nil (congrArg CoprodI.Word.toList wordOne)

variable {I : Type} {L V : I→Type} (E : ∀ i,L i→L i→Prop)
variable (o : ∀ i,V i) (X : ∀ i,Local (E i) (V i))

local notation "S" => (wedgeLocal E o X)
local notation "SArtin" => (Artin (wedgeLabels E))
private abbrev wedgeLoopFamily (i : I) := ↥(loops (X i) (o i))
local notation "J" => (wedgeLoopFamily E o X)
local notation "Iota" => (wedgeArtinInclusion E)

def wedgeLoopInclusion (i : I) : J i→*loops S none where
  toFun g := ⟨Iota i g.val,by
    change Path S none (Iota i g.val) none
    simpa only [wedge_site_root] using path_in_wedge E o X i g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def wedgeLoopMap : CoprodI J→*loops S none :=
  CoprodI.lift (wedgeLoopInclusion E o X)

local notation "φ" => (wedgeLoopMap E o X)
private def wedgeLoopReading : CoprodI J→*SArtin :=
  (loops S none).subtype.comp φ
local notation "F" => (wedgeLoopReading E o X)

theorem wedge_loop_map_injective : Function.Injective φ := by
  let f (i : I) := (loops (X i) (o i)).subtype
  let q : CoprodI J→*CoprodI (fun i=>Artin (E i)) :=
    CoprodI.lift (fun i=>(CoprodI.of (i:=i)).comp (f i))
  have comp : (readsWedgeArtin E).comp F=q := by
    apply CoprodI.ext_hom
    intro i
    ext g
    change readsWedgeArtin E ((wedgeLoopMap E o X) (CoprodI.of g)).val=q (CoprodI.of g)
    rw [wedgeLoopMap,CoprodI.lift_of]
    change ((readsWedgeArtin E).comp (Iota i)) g.val=q (CoprodI.of g)
    rw [reads_wedge_artin_inclusion]
    exact (CoprodI.lift_of _ _).symm
  have qinj : Function.Injective q := coprod_factorwise_injective f (fun i=>(loops (X i) (o i)).subtype_injective)
  intro a b eq
  apply qinj
  rw [←comp]
  exact congrArg (fun z : loops S none=>readsWedgeArtin E z.val) eq

private def HasWedgeReading (g : SArtin) (v : WedgeSites o) : Prop :=
  (v=none ∧ g∈(F).range) ∨
  ∃ i x w,wedgeSite o i x=v ∧ x≠o i ∧ Path (X i) (o i) w x ∧
    ∃ h∈(F).range,g=h*Iota i w

private theorem wedge_reading_at_site {g : SArtin} (i : I) (x : V i)
    (h : HasWedgeReading E o X g (wedgeSite o i x)) :
    ∃ w,Path (X i) (o i) w x ∧ ∃ a∈(F).range,g=a*Iota i w := by
  rcases h with ⟨root,read⟩|⟨j,y,w,same,off,path,k,mem,eq⟩
  · have xRoot : x=o i := wedge_site_injective o i (root.trans (wedge_site_root o i).symm)
    subst x
    exact ⟨1,.nil _,g,read,by rw [map_one,mul_one]⟩
  · by_cases agree : j=i
    · subst j
      obtain rfl : y=x := wedge_site_injective o i same
      exact ⟨w,path,k,mem,eq⟩
    · exact (off (different_wedge_sites_meet_at_root o agree same).1).elim

private theorem make_wedge_reading (i : I) {x : V i} {a : SArtin} {w : Artin (E i)}
    (mem : a∈(F).range) (p : Path (X i) (o i) w x) :
    HasWedgeReading E o X (a*Iota i w) (wedgeSite o i x) := by
  by_cases root : x=o i
  · subst x
    refine Or.inl ⟨wedge_site_root o i,(F).range.mul_mem mem ?_⟩
    exact ⟨CoprodI.of (i:=i) ⟨w,p⟩,by
      change (φ (CoprodI.of (i:=i) ⟨w,p⟩)).val=Iota i w
      rw [wedgeLoopMap,CoprodI.lift_of]
      rfl⟩
  · exact Or.inr ⟨i,x,w,rfl,root,p,a,mem,rfl⟩

private theorem read_path_in_wedge {g : SArtin} {v : WedgeSites o} (p : Path S none g v) :
    HasWedgeReading E o X g v := by
  induction p with
  | nil => exact Or.inl ⟨rfl,(F).range.one_mem⟩
  | plus a _ edge ih =>
    obtain ⟨x,y,xy,atX,rfl⟩ := edge
    obtain ⟨w,old,k,mem,rfl⟩ := wedge_reading_at_site E o X a.1 x (atX.symm ▸ ih)
    have next := make_wedge_reading E o X a.1 mem (old.plus a.2 xy)
    simpa only [map_mul,mul_assoc,wedge_artin_inclusion_gen] using next
  | minus a _ edge ih =>
    obtain ⟨y,x,yx,rfl,atX⟩ := edge
    obtain ⟨w,old,k,mem,rfl⟩ := wedge_reading_at_site E o X a.1 x (atX.symm ▸ ih)
    have next := make_wedge_reading E o X a.1 mem (old.minus a.2 yx)
    simpa only [map_mul,map_inv,mul_assoc,wedge_artin_inclusion_gen] using next

theorem wedge_loop_map_surjective : Function.Surjective φ := by
  intro g
  have inRange : g.val∈(F).range := by
    rcases read_path_in_wedge E o X g.property with ⟨_,ok⟩|⟨i,x,_,eq,off,_,_⟩
    · exact ok
    · exact (off (wedge_site_injective o i (eq.trans (wedge_site_root o i).symm))).elim
  obtain ⟨v,h⟩ := inRange
  exact ⟨v,Subtype.ext h⟩

def wedgeLoopEquiv : CoprodI J≃*loops S none :=
  MulEquiv.ofBijective φ ⟨wedge_loop_map_injective E o X,wedge_loop_map_surjective E o X⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical Monoid
noncomputable section

theorem finite_special_model_of_free_product {I : Type} [Finite I]
    {H : I→Type} [∀ i,Group (H i)] (model : ∀ i,FiniteSpecialModel (H i)) :
    FiniteSpecialModel (CoprodI H) := by
  classical
  choose L V finiteL finiteV E symm ir X o iso using model
  let _ : ∀ i,Finite (L i) := finiteL
  let _ : ∀ i,Finite (V i) := finiteV
  let e (i : I) := Classical.choice (iso i)
  let f : CoprodI H→*CoprodI (fun i=>↥(loops (X i) (o i))) :=
    CoprodI.lift (fun i=>(CoprodI.of (i:=i)).comp (e i).toMonoidHom)
  have onto : Function.Surjective f := by
    intro g
    induction g using CoprodI.induction_on with
    | one => exact ⟨1,map_one _⟩
    | of i g =>
      obtain ⟨h,rfl⟩ := (e i).surjective g
      exact ⟨CoprodI.of h,CoprodI.lift_of _ _⟩
    | mul g h ig ih =>
      obtain ⟨u,rfl⟩ := ig
      obtain ⟨v,rfl⟩ := ih
      exact ⟨u*v,map_mul _ _ _⟩
  let p := MulEquiv.ofBijective f ⟨coprod_factorwise_injective (fun i=>(e i).toMonoidHom) (fun i=>(e i).injective),onto⟩
  refine ⟨_,_,inferInstance,inferInstance,wedgeLabels E,?_,?_,wedgeLocal E o X,none,
    ⟨p.trans (wedgeLoopEquiv E o X)⟩⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨same,h⟩
    change i=j at same
    subst j
    exact ⟨rfl,symm i a b h⟩
  · rintro ⟨i,a⟩ ⟨same,h⟩
    have same : i=i := same
    exact ir i a h

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_special_model_of_free_product
