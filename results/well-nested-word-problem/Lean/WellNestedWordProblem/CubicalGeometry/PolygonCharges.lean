import WellNestedWordProblem.CubicalGeometry.IsolatedPolygonBounds

/-! Signed potentials for the isolated-side estimate. A peripheral coset
may occur on several unit sides. Between two consecutive visits its
potential can change only by the ordinary length of an admissible detour. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

def Whole (u : Coset P) (a : TaggedArc m P) : Prop := ¬ a.avoids u → a.path.n=1

noncomputable def charge (u : Coset P) (f : G → ℤ) (a : TaggedArc m P) : ℤ := by
  classical
  exact if a.path.n=1 ∧ a.tag 0=some u then f a.path.last - f a.path.first else 0

theorem whole_cases (u : Coset P) (f : G → ℤ) (a : TaggedArc m P) (h : Whole u a) :
    (a.avoids u ∧ charge u f a = 0) ∨
    (a.path.n=1 ∧ a.tag 0=some u ∧ a.path.first∈carrier P u ∧ a.path.last∈carrier P u ∧
      charge u f a=f a.path.last-f a.path.first) := by
  classical
  by_cases safe : a.avoids u
  · exact Or.inl ⟨safe,by
      have bad : ¬(a.path.n=1 ∧ a.tag 0=some u) := fun h => safe 0 (by omega) h.2
      simp [charge,bad]⟩
  · have n := h safe
    have hit : a.tag 0=some u := by
      by_contra miss
      apply safe
      intro i hi
      have eq : i=0 := by omega
      rwa [eq]
    have both := a.step 0 (by omega)
    rw [hit] at both
    exact Or.inr ⟨n,hit,both.1,by simpa [Arc.last,n] using both.2,by simp [charge,n,hit]⟩

noncomputable def Charges (u : Coset P) (f : G → ℤ) (s : List (TaggedArc m P)) : ℤ := (s.map (charge u f)).sum

@[simp] theorem charges_nil (u : Coset P) (f : G → ℤ) :
    Charges (m:=m) u f [] = 0 := rfl
@[simp] theorem charges_cons (u : Coset P) (f : G → ℤ) (a : TaggedArc m P) (s : List (TaggedArc m P)) :
    Charges u f (a::s) = charge u f a + Charges u f s := rfl
@[simp] theorem charges_append (u : Coset P) (f : G → ℤ) (a b : List (TaggedArc m P)) :
    Charges u f (a++b) = Charges u f a + Charges u f b := by simp [Charges]

theorem visits_bound (u : Coset P) (f : G → ℤ)
    (lip : ∀ x y, f x-f y ≤ (wordDistance m).d x y) (n B : Nat)
    (bypass : ∀ x y, x∈carrier P u → y∈carrier P u →
      ∀ s : List (TaggedArc m P), Chain x y s → (∀e∈s,e.avoids u) → s.length≤n → (wordDistance m).d x y≤B)
    (s : List (TaggedArc m P)) (pre : List (TaggedArc m P)) (x z y : G)
    (xu : x∈carrier P u) (yu : y∈carrier P u) (prev : Chain x z pre)
    (ok : ∀ a∈pre, a.avoids u) (rest : Chain z y s) (whole : ∀a∈s, Whole u a)
    (cap : pre.length+s.length≤n) :
    Charges u f s ≤ f y-f x+(s.length+1 : Nat)*(B:ℤ) := by
  classical
  induction s generalizing x z pre with
  | nil =>
    change z=y at rest
    subst z
    have d := bypass x y xu yu pre prev ok (by simpa using cap)
    have ld := lip x y
    simp
    omega
  | cons a s ih =>
    obtain ⟨st,tail⟩ := rest
    have rem : ∀a∈s, Whole u a := fun a ha => whole a (by simp [ha])
    rcases whole_cases u f a (whole a (by simp)) with ⟨safe,zero⟩|⟨_,_,first,last,delta⟩
    · have step : Chain x a.path.last (pre++[a]) :=
        (chain_append _ _).mpr ⟨z,prev,st,rfl⟩
      have small := ih (pre++[a]) x a.path.last xu step
        (by intro e mem; rcases List.mem_append.mp mem with h|h; exact ok e h
            obtain rfl := List.mem_singleton.mp h; exact safe) tail rem (by simp at *; omega)
      simp only [charges_cons,zero,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      nlinarith
    · have piece : Chain x a.path.first pre := st ▸ prev
      have bound := bypass x _ xu first pre piece ok (by simp at cap; omega)
      have small := ih [] a.path.last a.path.last last rfl (by simp) tail rem (by simp at *; omega)
      simp only [charges_cons,delta,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      nlinarith [lip x a.path.first]

theorem cycle_charge_bound (u : Coset P) (f : G → ℤ)
    (lip : ∀ x y, f x-f y ≤ (wordDistance m).d x y) (n B : Nat)
    (bypass : ∀ x y, x∈carrier P u → y∈carrier P u →
      ∀ s : List (TaggedArc m P), Chain x y s → (∀e∈s,e.avoids u) → s.length≤n → (wordDistance m).d x y≤B)
    (s : List (TaggedArc m P)) (x : G) (loop_ : Chain x x s) (whole : ∀a∈s, Whole u a)
    (cap : s.length≤n) : Charges u f s ≤ (n+1 : Nat)*(B:ℤ) := by
  classical
  by_cases van : ∀a∈s, charge u f a=0
  · have zero : Charges u f s=0 := List.sum_eq_zero (by simpa using van)
    rw [zero]; positivity
  · push Not at van
    obtain ⟨a,ha,nz⟩ := van
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
    rcases whole_cases u f a (whole a (by simp)) with ⟨_,bad⟩|⟨_,_,first,_,_⟩
    · exact (nz bad).elim
    obtain ⟨z,left,st,right⟩ := (chain_append _ _).mp loop_
    have circ : Chain a.path.first a.path.first (a::(r++l)) :=
      ⟨rfl,(chain_append _ _).mpr ⟨x,right,st ▸ left⟩⟩
    have b := visits_bound u f lip n B bypass (a::(r++l)) [] a.path.first a.path.first a.path.first
      first first rfl (by simp) circ (by simpa [or_comm,or_left_comm,or_assoc] using whole)
      (by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using cap)
    simp only [charges_cons,charges_append,sub_self,zero_add] at *
    have len : (a::(r++l)).length+1≤n+1 := by simp at *; omega
    have len' : (↑((a::(r++l)).length+1):ℤ) ≤ (↑(n+1):ℤ) := by exact_mod_cast len
    have factor := mul_le_mul_of_nonneg_right len' (Int.natCast_nonneg B)
    linarith

#print axioms cycle_charge_bound
end WellNestedWordProblem.CubicalGeometry.Depth
