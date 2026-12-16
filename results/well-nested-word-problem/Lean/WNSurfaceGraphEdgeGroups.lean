import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
/-! Single-edge amalgam and HNN presentations, expressed as explicit
quotients of a coproduct by the normal closure of the boundary equation. -/
namespace WellNestedWordProblem.SurfaceGraph.Edge
open scoped Monoid.Coprod
variable {A B G H:Type} [Group A] [Group B] [Group G] [Group H]

abbrev NS (r:G) := Subgroup.normalClosure ({r}:Set G)
abbrev Kill (r:G) := G ⧸ NS r
def quotient (r:G) : G→*Kill r := QuotientGroup.mk' _
theorem vanishes (r:G) : quotient r r=1 := (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure (Set.mem_singleton r))

def descend {r:G} (f:G→*H) (rel:f r=1) : Kill r→*H := QuotientGroup.lift _ f
  (Subgroup.normalClosure_le_normal (by simpa using rel))
theorem descended {r:G} (f:G→*H) (h:f r=1) : (descend f h).comp (quotient r)=f := rfl
theorem quotient_ext {r:G} {f q:Kill r→*H} (e:f.comp (quotient r)=q.comp (quotient r)) : f=q := by
  apply MonoidHom.ext; intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (NS r) x; exact DFunLike.congr_fun e g

def junction (p:A) (q:B) : A ∗ B := Monoid.Coprod.inl p * Monoid.Coprod.inr q
abbrev Union (p:A) (q:B) := Kill (junction p q)
def lhs (p:A) (q:B) : A→*Union p q := (quotient _).comp Monoid.Coprod.inl
def rhs (p:A) (q:B) : B→*Union p q := (quotient _).comp Monoid.Coprod.inr

theorem opposite (p:A) (q:B) : rhs p q q=(lhs p q p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  exact (map_mul (quotient (junction p q)) _ _).symm.trans (vanishes (junction p q))

def merge {p:A} {q:B} (f:A→*H) (k:B→*H) (e:k q=(f p)⁻¹) : Union p q→*H :=
  descend (Monoid.Coprod.lift f k) (by simp [junction,e])

theorem mergeL {p:A} {q:B} (f:A→*H) (k:B→*H) (e:k q=(f p)⁻¹) : (merge f k e).comp (lhs p q)=f := rfl
theorem mergeR {p:A} {q:B} (f:A→*H) (k:B→*H) (e:k q=(f p)⁻¹) : (merge f k e).comp (rhs p q)=k := rfl
theorem union_ext {p:A} {q:B} {f k:Union p q→*H} (l:f.comp (lhs p q)=k.comp (lhs p q))
    (r:f.comp (rhs p q)=k.comp (rhs p q)) : f=k :=
  quotient_ext (Monoid.Coprod.hom_ext l r)

def loopRel (p q:A) : A ∗ Multiplicative ℤ :=
  let t : A ∗ Multiplicative ℤ := Monoid.Coprod.inr (Multiplicative.ofAdd (1:ℤ))
  let x := (Monoid.Coprod.inl : A→*A ∗ Multiplicative ℤ)
  x q*(t*(x p)⁻¹*t⁻¹)⁻¹
abbrev Loop (p q:A) := Kill (loopRel p q)
def vertex (p q:A) : A→*Loop p q := (quotient _).comp Monoid.Coprod.inl
def stable (p q:A) : Loop p q := quotient (loopRel p q) (Monoid.Coprod.inr (Multiplicative.ofAdd (1:ℤ)))

theorem relation (p q:A) : vertex p q q=stable p q*(vertex p q p)⁻¹*(stable p q)⁻¹ := by
  apply eq_of_mul_inv_eq_one
  let F := quotient (loopRel p q)
  have eval (φ:(A ∗ Multiplicative ℤ)→*Loop p q) : φ (loopRel p q)=φ (Monoid.Coprod.inl q)*(φ (Monoid.Coprod.inr (Multiplicative.ofAdd (1:ℤ)))*(φ (Monoid.Coprod.inl p))⁻¹*(φ (Monoid.Coprod.inr (Multiplicative.ofAdd (1:ℤ))))⁻¹)⁻¹ := by
    simp only [loopRel,map_mul,map_inv]
  exact (eval F).symm.trans (vanishes (loopRel p q))

def cyclic (v:H) : Multiplicative ℤ→*H where
  toFun := fun n=>v^n.toAdd
  map_one' := zpow_zero _
  map_mul' := fun _ _=>zpow_add .. 

def close {p q:A} (f:A→*H) (v:H) (e:f q=v*(f p)⁻¹*v⁻¹) : Loop p q→*H :=
  descend (Monoid.Coprod.lift f (cyclic v)) (by simp [loopRel,e,cyclic])

theorem close_vertex {p q:A} (f:A→*H) (v:H) (e:f q=v*(f p)⁻¹*v⁻¹) : (close f v e).comp (vertex p q)=f := rfl
theorem close_stable {p q:A} (f:A→*H) (v:H) (e:f q=v*(f p)⁻¹*v⁻¹) : close f v e (stable p q)=v := zpow_one v
theorem loop_ext {p q:A} {f k:Loop p q→*H} (l:f.comp (vertex p q)=k.comp (vertex p q))
    (r:f (stable p q)=k (stable p q)) : f=k := by
  apply quotient_ext
  apply Monoid.Coprod.hom_ext l
  apply MonoidHom.ext; intro n
  have rep : n=(Multiplicative.ofAdd (1:ℤ))^n.toAdd := by apply Multiplicative.toAdd.injective; simp
  rw [rep,map_zpow,map_zpow]
  exact congrArg (·^n.toAdd) r
end WellNestedWordProblem.SurfaceGraph.Edge
