import WNPlaneNormalPower
import WNGeometryProperness
import WNPlaneCyclicMinimal

/-! Concrete conjugate cyclic axes. An index is the unordered pair
consisting of a chosen conjugate of a generator and its inverse. -/
namespace WNPlane.Axes
open MullerSchupp.ParentCosets (Related InfiniteOrder E)
open WellNestedWordProblem.Geometry.Relative
attribute [local instance] WNPlane.projectInstance
variable {G J : Type} [Group G]

def push (g a : G) : G := MulAut.conj g a
def pair (a : G) : Set G := {x | x=a ∨ x=a⁻¹}

theorem pair_iff (a b : G) : pair a=pair b ↔ a=b ∨ a=b⁻¹ := by
  constructor
  · intro h
    have self : a∈pair a := Or.inl rfl
    change a∈pair b
    rw [←h]; exact self
  · rintro (rfl|rfl)
    · rfl
    · ext x; simp [pair,or_comm]

theorem sign_related {a b : G} (h : a=b ∨ a=b⁻¹) : Related a b := by
  rcases h with rfl|rfl
  · exact MullerSchupp.ParentCosets.related_refl _
  · exact ShortCoset.inverse_line _

theorem pair_push (g : G) {a b : G} (e : pair a=pair b) : pair (push g a)=pair (push g b) := by
  apply (pair_iff _ _).mpr
  rcases (pair_iff _ _).mp e with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (map_inv _ _)

theorem push_push (g h a : G) : push g (push h a)=push (g*h) a := by simp [push,MulAut.conj_apply,mul_assoc]
@[simp] theorem push_one (a : G) : push 1 a=a := by simp [push]
theorem push_related (x : G) {a b : G} (h : Related a b) : Related (push x a) (push x b) := MullerSchupp.ParentCosets.related_conj x h

def Index (rho : J→G) := {s : Set G // ∃p:J×G, s=pair (push p.2 (rho p.1))}
def point (rho : J→G) (j : J) (x : G) : Index rho := ⟨pair (push x (rho j)),(j,x),rfl⟩
noncomputable def origin {rho : J→G} (i : Index rho) : J×G := Classical.choose i.property
noncomputable def gen {rho : J→G} (i : Index rho) : G := push (origin i).2 (rho (origin i).1)
theorem chosen {rho : J→G} (i : Index rho) : pair (gen i)=i.val := (Classical.choose_spec i.property).symm

def Distinct (rho : J→G) := ∀j k x,Related (push x (rho j)) (rho k)→j=k
def Rigid (rho : J→G) := ∀j x,E (rho j) x → pair (push x (rho j))=pair (rho j)

private theorem signed_transport (rho : J→G) (x : G) (j : J) :
    push x (gen (point rho j 1))=gen (point rho j x) ∨ push x (gen (point rho j 1))=(gen (point rho j x))⁻¹ := by
  apply (pair_iff _ _).mp
  have base : pair (gen (point rho j 1))=pair (rho j) := by simpa [point] using chosen (point rho j 1)
  exact (pair_push x base).trans (chosen (point rho j x)).symm

private theorem integerPower (g : G) (z : ℤ) : MullerSchupp.CyclicWeightCoordinates.zpow g z=g^z := by
  cases z with
  | ofNat n => exact (natPow_project _ _).trans (zpow_natCast _ _).symm
  | negSucc n => change MullerSchupp.ParentCosets.pow g⁻¹ (n+1)=_; simp [natPow_project,zpow_negSucc,inv_pow]

noncomputable def frame (rho : J→G) (diff : Distinct rho) : WellNestedWordProblem.Geometry.Relative.Axes G J (Index rho) := by
  classical
  let flip (x : G) (j : J) := decide (push x (gen (point rho j 1))≠gen (point rho j x))
  refine ⟨gen,fun j => point rho j 1,fun x j => point rho j x,flip,fun j => rfl,?_,?_⟩
  · intro x i j h
    have v := congrArg Subtype.val h
    change pair (push x (rho j))=pair (push 1 (rho i)) at v
    rw [push_one] at v
    exact diff _ _ _ (sign_related ((pair_iff _ _).mp v))
  · intro x j z
    change push x (MullerSchupp.CyclicWeightCoordinates.zpow _ z)=MullerSchupp.CyclicWeightCoordinates.zpow _ (sign (flip x j) z)
    rw [integerPower,integerPower,show push x (gen (point rho j 1)^z)=(push x (gen (point rho j 1)))^z from map_zpow _ _ _]
    by_cases keep : push x (gen (point rho j 1))=gen (point rho j x)
    · simp [flip,keep,sign]
    · obtain inv := (signed_transport rho x j).resolve_left keep
      have switch : flip x j=true := by simp [flip,keep]
      rw [switch,inv]; simp [sign]

theorem peripheral (rho : J→G) (diff : Distinct rho) (rigid : Rigid rho) (j : J) (x : G) :
    Peripheral (frame rho diff) j x ↔ E (rho j) x := by
  change point rho j x=point rho j 1 ↔ _
  constructor
  · intro h
    have v := congrArg Subtype.val h
    change pair (push x (rho j))=pair (push 1 (rho j)) at v
    rw [push_one] at v
    exact MullerSchupp.ParentCosets.related_symm (sign_related ((pair_iff _ _).mp v))
  · intro h; apply Subtype.ext; change pair (push x (rho j))=pair (push 1 (rho j))
    rw [push_one]; exact rigid j x h

theorem distinct_indices (rho : J→G) (diff : Distinct rho) (rigid : Rigid rho) {i t : Index rho}
    (h : Related (gen i) (gen t)) : i=t := by
  have lemma' (j k : J) (x y : G) (rel : Related (push x (rho j)) (push y (rho k))) :
      pair (push x (rho j))=pair (push y (rho k)) := by
    have v := push_related y⁻¹ rel
    rw [push_push,push_push,inv_mul_cancel,push_one] at v
    obtain rfl := diff j k _ v
    have eq := pair_push y (rigid j (y⁻¹*x) (MullerSchupp.ParentCosets.related_symm v))
    rw [push_push,mul_inv_cancel_left] at eq
    exact eq
  exact Subtype.ext ((chosen i).symm.trans ((lemma' _ _ _ _ h).trans (chosen t)))

theorem infinite_gen (rho : J→G) (live : ∀j,InfiniteOrder (rho j)) (i : Index rho) :
    InfiniteOrder (gen i) := MullerSchupp.ParentCosets.infinite_conj _ (live _)

#print axioms distinct_indices
end WNPlane.Axes
