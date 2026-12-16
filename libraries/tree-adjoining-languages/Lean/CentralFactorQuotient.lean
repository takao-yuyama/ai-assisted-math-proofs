import NilpotentCenterReduction

namespace TreeAdjoiningLanguages.CentralFactor
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CenterGeometry TreeAdjoiningLanguages.NilpotentCenterReduction
variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

def meet (H K : Subgroup G) : Subgroup G :=
  ⟨fun a => H.mem a ∧ K.mem a,⟨H.one,K.one⟩,fun a b => ⟨H.mul a.1 b.1,K.mul a.2 b.2⟩,
    fun a => ⟨H.inv a.1,K.inv a.2⟩⟩
abbrev Carrier (H : Subgroup G) := {g : G // H.mem g}

def inside (H K : Subgroup G) : Subgroup (Carrier H) :=
  ⟨fun a => K.mem a.val,K.one,fun a b => K.mul a b,fun a => K.inv a⟩

def orbit (I : Subgroup G) : Setoid G where
  r a b := ∃ i, I.mem i ∧ a=i ⋆ b
  iseqv := {
    refl a := ⟨𝟙,I.one,by simp⟩
    symm := by rintro a b ⟨i,hi,rfl⟩; exact ⟨ι i,I.inv hi,by simp⟩
    trans := by rintro a b c ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩; exact ⟨i ⋆ j,I.mul hi hj,(GroupLaw.assoc ..).symm⟩
  }

abbrev Cosets (I : Subgroup G) := Quotient (orbit I)
class CentralKernel (I : Subgroup G) : Prop where
  commutes : ∀ {i}, I.mem i → ∀ g, i ⋆ g=g ⋆ i

private def qmul (I : Subgroup G) [CentralKernel I] (x y : Cosets I) : Cosets I :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk (orbit I) (a ⋆ b)) (by
    rintro a b c d ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    apply Quotient.sound
    refine ⟨i ⋆ j,I.mul hi hj,?_⟩
    simp only [GroupLaw.assoc]; rw [← GroupLaw.assoc c j,← CentralKernel.commutes hj c,GroupLaw.assoc])
private def qinv (I : Subgroup G) [CentralKernel I] (x : Cosets I) : Cosets I :=
  Quotient.liftOn x (fun a => Quotient.mk (orbit I) (ι a)) (by
    rintro a b ⟨i,hi,rfl⟩
    exact Quotient.sound ⟨ι i,I.inv hi,by rw [MullerSchupp.PathGrowth.inv_product,CentralKernel.commutes (I.inv hi)]⟩)

instance quotientLaw (I : Subgroup G) [CentralKernel I] : GroupLaw (Cosets I) where
  one := Quotient.mk _ 𝟙
  mul := qmul I
  inv := qinv I
  assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (Quotient.mk (orbit I)) (GroupLaw.assoc x y z)
  one_mul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit I)) (GroupLaw.one_mul x)
  mul_one a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit I)) (GroupLaw.mul_one x)
  inv_mul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit I)) (GroupLaw.inv_mul x)
  mul_inv a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit I)) (GroupLaw.mul_inv x)

def projection (I : Subgroup G) [CentralKernel I] : Hom G (Cosets I) :=
  ⟨Quotient.mk (orbit I),rfl,fun _ _ => rfl⟩

theorem killed (I : Subgroup G) [CentralKernel I] {i : G} (hi : I.mem i) : (projection I).map i=𝟙 :=
  Quotient.sound ⟨i,hi,(GroupLaw.mul_one _).symm⟩

theorem centralKernel_inside_of_commute {H K : Subgroup G} (comm : ∀ h, H.mem h → ∀ k, K.mem k → h ⋆ k=k ⋆ h) :
    CentralKernel (inside H K) :=
  ⟨fun {i} hi g => Subtype.ext ((comm g.val g.property i.val hi).symm)⟩

theorem index_of_finite {H K : Subgroup G} (fin : ¬ ∀ xs : List (Cosets (inside H K)), ∃ a, a ∉ xs) :
    Index (meet H K) H := by
  classical
  obtain ⟨qs,cover⟩ : ∃ qs : List (Cosets (inside H K)), ∀ q, q ∈ qs := by simpa using fin
  let r := fun q : Cosets (inside H K) => (Quotient.exists_rep q).choose
  have repr (q : Cosets (inside H K)) : Quotient.mk (orbit (inside H K)) (r q)=q :=
    (Quotient.exists_rep q).choose_spec
  refine ⟨fun _ h => h.1, qs.map (fun q => (r q).val),?_,?_⟩
  · intro _ member; obtain ⟨q,_,rfl⟩ := List.mem_map.mp member; exact (r q).property
  · intro a ha
    let val : Carrier H := ⟨a,ha⟩
    let q := Quotient.mk (orbit (inside H K)) val
    obtain ⟨i,hi,eq⟩ := Quotient.exact (repr q).symm
    refine ⟨(r q).val,List.mem_map.mpr ⟨q,cover q,rfl⟩,H.mul ha (H.inv (r q).property),?_⟩
    have h := congrArg Subtype.val eq
    change a=i.val ⋆ (r q).val at h
    simpa [h,GroupLaw.assoc] using (show K.mem i.val from hi)

private instance unitLaw : GroupLaw Unit where
  one := ()
  mul _ _ := ()
  inv _ := ()
  assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  mul_inv _ := rfl
  inv_mul _ := rfl

theorem abelian_nilpotent (ab : ∀ a : G, TreeAdjoiningLanguages.NilpotentCenterReduction.Central a) : Nilpotent G :=
  Nilpotent.extend (⟨fun _ => (),rfl,fun _ _ => rfl⟩ : Hom G Unit)
    (fun _ => ⟨𝟙,rfl⟩) (fun a _ => ab a) (Nilpotent.trivial fun _ => rfl)

theorem finite_factor_vc (center : MullerSchupp.CenterCommensurator.CentralFiniteIndex G) (H K : Subgroup G)
    (fg : MullerSchupp.PathGrowth.FinitelyGenerated H.mem) (comm : ∀ h, H.mem h → ∀ k, K.mem k → h ⋆ k=k ⋆ h)
    (fin : ¬ ∀ xs : List (Cosets (inside H K)), ∃ a, a ∉ xs) : MullerSchupp.CheckedPathLanguages.VirtuallyCyclic H.mem :=
  vc_of_virtually_nilpotent center H fg ⟨meet H K,index_of_finite fin,abelian_nilpotent
    (fun a b => Subtype.ext (comm a.val a.property.1 b.val b.property.2))⟩

end TreeAdjoiningLanguages.CentralFactor
