import WNPowerRays
import WNPlaneCommensurator

/-! A closed special case of the big-powers argument. With at most three
syllables, the values at exponents one and two force commuting directions.
For infinite-order elements of these groups, commuting directions agree. -/
namespace WellNestedWordProblem.ShortPowers
open WNPlane WellNestedMCFG
open MullerSchupp.ParentCosets (pow Related InfiniteOrder UpToInv)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.PowerRays (separated product)
attribute [local instance] WNPlane.projectInstance

private theorem nat_order {X : Type} [Group X] {a : X} (inf : InfiniteOrder a) : ¬ IsOfFinOrder a := by
  rintro fin
  obtain ⟨n,hn,h⟩ := fin.exists_pow_eq_one
  exact inf n hn ((natPow_project a n).trans h)

private theorem int_related {X : Type} [Group X] (a b : X) {p q : Int}
    (hp : p≠0) (hq : q≠0) (eq : a^p=b^q) : Related a b := by
  refine ⟨p.natAbs,q.natAbs,Int.natAbs_pos.mpr hp,Int.natAbs_pos.mpr hq,?_⟩
  unfold UpToInv
  rw [natPow_project,natPow_project]
  change _ = _ ∨ _ = (_ : X)⁻¹
  cases p <;> cases q <;> simp only [Int.ofNat_eq_natCast,zpow_natCast,zpow_negSucc] at eq
  · exact Or.inl eq
  · exact Or.inr eq
  · exact Or.inr (inv_inj.mp (by simpa using eq))
  · exact Or.inl (inv_inj.mp eq)

theorem related_of_commute {X : Type} [Group X] (no : ¬Nonempty (PlaneEmbedding X))
    (a b : X) (ia : InfiniteOrder a) (ib : InfiniteOrder b) (comm : Commute a b) : Related a b := by
  classical
  let f (v : ℤ×ℤ) := a^v.1 * b^v.2
  have add (u v : ℤ×ℤ) : f (u+v)=f u*f v := by
    change a^(u.1+v.1)*b^(u.2+v.2)=_
    simp only [f,zpow_add]
    exact ((comm.zpow_zpow v.1 u.2).mul_mul_mul_comm _ _)
  have noninj : ¬Function.Injective f := fun inj => no ⟨⟨f,inj,by simp [f]; rfl,add⟩⟩
  obtain ⟨u,v,eq,ne⟩ : ∃ u v, f u=f v ∧ u≠v := by simpa [Function.Injective] using noninj
  have kernel : f (u-v)=1 := by
    apply mul_right_cancel (b := f v)
    rw [←add,sub_add_cancel,one_mul,eq]
  have h : a^(u.1-v.1)=b^(v.2-u.2) := by
    rw [show v.2-u.2 = -(u.2-v.2) by omega,zpow_neg]
    exact eq_inv_of_mul_eq_one_left kernel
  have nonzero : u.1-v.1≠0 := by
    intro zero
    have eq₁ : u.1=v.1 := by omega
    have e : b^(v.2-u.2)=b^(0:ℤ) := by simpa [zero] using h.symm
    have eq₂ := injective_zpow_iff_not_isOfFinOrder.mpr (nat_order ib) e
    exact ne (Prod.ext eq₁ (by omega))
  have other : v.2-u.2≠0 := by
    intro zero
    apply nonzero
    apply injective_zpow_iff_not_isOfFinOrder.mpr (nat_order ia)
    simpa [zero] using h
  exact int_related a b nonzero other h

private theorem short_identity {X : Type} [Group X] (no : ¬Nonempty (PlaneEmbedding X)) (w : List X)
    (len : 0<w.length ∧ w.length≤3) (apart : separated w) (inf : ∀ a∈w, InfiniteOrder a)
    (id : ∀ t, read (fun g => pow g t) w=1) : False := by
  have asProd (t : Nat) (l : List X) : read (fun g => pow g t) l=(l.map (fun g => g^t)).prod := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change pow a t * read (fun g => pow g t) l = a^t * (l.map (fun g => g^t)).prod
      rw [natPow_project,ih]
  have one := id 1
  have two := id 2
  rw [asProd] at one two
  cases w with
  | nil => simp at len
  | cons a w =>
    cases w with
    | nil =>
      apply inf a (by simp) 1 (by decide)
      rw [natPow_project]
      change a^(1:Nat)=(1:X)
      simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using one
    | cons b w =>
      have ha : InfiniteOrder a := inf a (by simp)
      have hb : InfiniteOrder b := inf b (by simp)
      have diff : ¬Related a b := apart.1
      apply diff
      apply related_of_commute no _ _ ha hb
      cases w with
      | nil =>
        have rel : a*b=1 := by simpa using one
        obtain rfl : a=b⁻¹ := eq_inv_of_mul_eq_one_left rel
        exact (Commute.refl b).inv_left
      | cons c rest =>
        have empty : rest=[] := by simpa using (show rest.length=0 by simp at len; omega)
        subst rest
        have h₁ : a*(b*c)=1 := by simpa using one
        have h₂ : a^2*(b^2*c^2)=1 := by simpa using two
        have invc : c=(a*b)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h₁)
        have h₃ : a^2*b^2=(a*b)^2 := by
          rw [invc,inv_pow] at h₂
          rw [←mul_assoc] at h₂
          exact mul_inv_eq_one.mp h₂
        have inner : a*(a*b)*b=a*(b*a)*b := by simpa [pow_two,mul_assoc] using h₃
        exact mul_left_cancel (mul_right_cancel inner)

theorem at_most_three {X T : Type} [Group X] {ev : T→X} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (a : Fin n→X) (hn : 0<n ∧ n≤3)
    (apart : separated ((List.finRange n).map a)) (inf : ∀ i, InfiniteOrder (a i)) :
    ∃ B : Nat, ∀ x : Fin n→Nat, (∀ i, B<x i) → product a x (List.finRange n)≠1 := by
  classical
  by_contra! fail
  have co : ∀ B : Nat, ∃ x : Fin n→Nat, product a x (List.finRange n)=1 ∧ ∀ i,B<x i := by
    intro B; obtain ⟨x,h,eq⟩ := fail B; exact ⟨x,eq,h⟩
  obtain ⟨w,len,sep,live,all⟩ := WellNestedWordProblem.PowerRays.equal_power_reduction m wp a apart inf co
  exact short_identity (no_plane m wp) w (len ▸ hn) sep live all

#print axioms at_most_three
end WellNestedWordProblem.ShortPowers
