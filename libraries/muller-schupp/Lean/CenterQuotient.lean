import CenterCommensurator
import CenterGeodesic

/-! The actual quotient by a central cyclic subgroup and the change from
ambient to marked finitely generated subgroups used by the local descent. -/
namespace MullerSchupp.CenterQuotient

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages MullerSchupp.CyclicWeightCoordinates MullerSchupp.CenterGeometry MullerSchupp.CenterCommensurator
variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

def orbit (z : G) : Setoid G where
  r x y := ∃ i : Int, x=zpow z i ⋆ y
  iseqv := {
    refl x := ⟨0,by simp⟩
    symm := by
      rintro a b ⟨i,rfl⟩
      exact ⟨-i,by simp [← zpow_inv]⟩
    trans := by
      rintro a b c ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨i+j,by simp [zpow_add,GroupLaw.assoc]⟩
  }

abbrev Cosets (z : G) := Quotient (orbit z)

class Central (z : G) : Prop where
  commutes : ∀ g, z ⋆ g=g ⋆ z

def qmul (z : G) [Central z] (x y : Cosets z) : Cosets z :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk (orbit z) (a ⋆ b)) (by
    rintro a b c d ⟨i,rfl⟩ ⟨j,rfl⟩
    apply Quotient.sound
    refine ⟨i+j,?_⟩
    simp only [zpow_add,GroupLaw.assoc]
    rw [← GroupLaw.assoc c (zpow z j),← zpow_central (Central.commutes (z := z)) j c,GroupLaw.assoc])

def qinv (z : G) [Central z] (x : Cosets z) : Cosets z :=
  Quotient.liftOn x (fun a => Quotient.mk (orbit z) (ι a)) (by
    rintro a b ⟨i,rfl⟩
    apply Quotient.sound
    exact ⟨-i,by simp [zpow_inv,zpow_central (Central.commutes (z := z)) (-i) (ι b)]⟩)

instance quotientLaw (z : G) [Central z] : GroupLaw (Cosets z) where
  one := Quotient.mk _ 𝟙
  mul := qmul z
  inv := qinv z
  assoc a b c := Quotient.inductionOn₃ a b c fun x y t => congrArg (Quotient.mk (orbit z)) (GroupLaw.assoc x y t)
  one_mul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit z)) (GroupLaw.one_mul x)
  mul_one a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit z)) (GroupLaw.mul_one x)
  inv_mul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit z)) (GroupLaw.inv_mul x)
  mul_inv a := Quotient.inductionOn a fun x => congrArg (Quotient.mk (orbit z)) (GroupLaw.mul_inv x)

def projection (z : G) [Central z] : Hom G (Cosets z) :=
  ⟨Quotient.mk (orbit z),rfl,fun _ _ => rfl⟩

theorem kills (z : G) [Central z] : (projection z).map z=𝟙 := by
  apply Quotient.sound
  exact ⟨1,by simp [zpow,pow]⟩

def NoInfiniteQuotient (z : G) : Prop :=
  ∀ (Q : Type) [GroupLaw Q] (π : Hom G Q), (∀ y, ∃ x, π.map x=y) → π.map z=𝟙 →
    (∀ ys : List Q, ∃ y, y ∉ ys) → False

theorem central_cover (z : G) (central : ∀ g, z ⋆ g=g ⋆ z) (obstruction : NoInfiniteQuotient z) :
    ∃ reps, Covered z reps (fun _ : G => True) := by
  classical
  letI : Central z := ⟨central⟩
  have finite := obstruction (Cosets z) (projection z) Quotient.exists_rep (kills z)
  obtain ⟨ys,bounded⟩ := Classical.not_forall.mp finite
  let choose (y : Cosets z) := Classical.choose (Quotient.exists_rep y)
  have rep (y : Cosets z) : (projection z).map (choose y)=y := Classical.choose_spec (Quotient.exists_rep y)
  refine ⟨ys.map choose,?_⟩
  intro g _
  let y := (projection z).map g
  have present : y ∈ ys := Classical.byContradiction (fun no => bounded ⟨y,no⟩)
  refine ⟨choose y,List.mem_map.mpr ⟨y,present,rfl⟩,?_⟩
  exact Quotient.exact (rep y).symm

instance subgroupLaw (s : Subgroup G) : GroupLaw {g : G // s.mem g} where
  one := ⟨𝟙,s.one⟩
  mul a b := ⟨a.val ⋆ b.val,s.mul a.property b.property⟩
  inv a := ⟨ι a.val,s.inv a.property⟩
  assoc _ _ _ := Subtype.ext (GroupLaw.assoc _ _ _)
  one_mul _ := Subtype.ext (GroupLaw.one_mul _)
  mul_one _ := Subtype.ext (GroupLaw.mul_one _)
  inv_mul _ := Subtype.ext (GroupLaw.inv_mul _)
  mul_inv _ := Subtype.ext (GroupLaw.mul_inv _)

def includeSubgroup (s : Subgroup G) : Hom {g : G // s.mem g} G := ⟨Subtype.val,rfl,fun _ _ => rfl⟩

theorem Hom.zpower {F K : Type} [GroupLaw F] [GroupLaw K] (π : Hom F K) (a : F) (i : Int) :
    π.map (zpow a i)=zpow (π.map a) i := by
  cases i with
  | ofNat n => exact π.power a n
  | negSucc n => simp [zpow,π.power,π.inverse]

theorem central_of_letters (xs : List G) {z : G} (gens : ∀ a ∈ xs, conj a z=z)
    {a : G} (ha : Generated xs a) : conj a z=z := by
  induction ha with
  | one => exact one_conj _
  | letter h => exact gens _ h
  | mul _ _ hx hy => rw [conj_comp,hy,hx]
  | @inv a _ hx =>
    have canc := congrArg (conj (ι a)) hx
    simpa only [← conj_comp,GroupLaw.inv_mul,one_conj] using canc.symm

theorem central_subgroup {xs : List G} {z : G} (hz : Generated xs z)
    (gens : ∀ a ∈ xs, conj a z=z) :
    ∀ g : {g : G // (subgroupOn xs).mem g},
      (⟨z,hz⟩ : {g : G // (subgroupOn xs).mem g}) ⋆ g = g ⋆ ⟨z,hz⟩ := by
  intro g
  have comm := congrArg (fun a => a ⋆ g.val) (central_of_letters xs gens g.property)
  apply Subtype.ext
  change z ⋆ g.val=g.val ⋆ z
  simpa [conj,GroupLaw.assoc] using comm.symm

/-- It suffices to rule out the infinite image killing the axis in each
intrinsically marked finitely generated subgroup. -/
theorem central_finite_index (obstruction : ∀ (xs : List G) (z : G) (hz : Generated xs z),
    InfiniteOrder z → (∀ a ∈ xs, conj a z=z) →
    NoInfiniteQuotient (⟨z,hz⟩ : {g : G // (subgroupOn xs).mem g})) :
    CentralFiniteIndex G := by
  intro xs z hz inf center
  let H := subgroupOn xs
  let c : {g : G // H.mem g} := ⟨z,hz⟩
  obtain ⟨reps,cover⟩ := central_cover c (central_subgroup hz center) (obstruction xs z hz inf center)
  let incl := includeSubgroup H
  refine ⟨reps.map incl.map,?_⟩
  intro x hx
  obtain ⟨r,hr,i,eq⟩ := cover ⟨x,hx⟩ trivial
  refine ⟨incl.map r,List.mem_map.mpr ⟨r,hr,rfl⟩,i,?_⟩
  change incl.map ⟨x,hx⟩=zpow (incl.map c) i ⋆ incl.map r
  simpa only [incl.mult,Hom.zpower] using congrArg incl.map eq

end MullerSchupp.CenterQuotient
