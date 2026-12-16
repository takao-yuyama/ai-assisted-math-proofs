import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {G X:Type} [Group G]

/-- A parametrized path in a Cayley graph. The step records its signed
generator as a group element, so it also determines the path in the
reverse direction. -/
structure Track (G:Type) [Group G] where
  at_:ℤ→G
  step:ℤ→G
  move:∀i,at_ (i+1)=at_ i*step i

namespace Track
variable (p q:Track G)
theorem periodic_window {f g:ℤ→X} (n:ℕ) (pos:0<n)
    (hf:Function.Periodic f (n:ℤ)) (hg:Function.Periodic g (n:ℤ))
    (agree:∀i:Fin n,f i.val=g i.val):f=g:=by
  funext z
  let r:=z%(n:ℤ)
  have rp:0≤r:=Int.emod_nonneg _ (by exact_mod_cast pos.ne')
  have rn:r<(n:ℤ):=Int.emod_lt_of_pos _ (by exact_mod_cast pos)
  let k:Fin n:=⟨r.toNat,by omega⟩
  have rem:k.val=(r:ℤ):=Int.toNat_of_nonneg rp
  have rep:r+z/(n:ℤ)*(n:ℤ)=z:=by simpa only [mul_comm (z / (n:ℤ))] using Int.emod_add_mul_ediv z n
  have carry {u:ℤ→X} (period:Function.Periodic u (n:ℤ)):u z=u r:=by
    rw [←rep];exact period.int_mul _ _
  exact (carry hf).trans ((rem ▸ agree k).trans (carry hg).symm)

theorem extend (h:G) (base:h*p.at_ 0=q.at_ 0) (steps:p.step=q.step):∀z,h*p.at_ z=q.at_ z:=by
  intro z
  induction z using Int.induction_on with
  | zero=>exact base
  | succ i ih=>rw [p.move,q.move,←mul_assoc,ih,steps]
  | pred i ih=>
    have left:=p.move (-(i:ℤ)-1)
    have right:=q.move (-(i:ℤ)-1)
    simp only [sub_add_cancel] at left right
    rw [left,right,←mul_assoc,steps] at ih
    exact mul_right_cancel ih

def shifted (i:ℤ):Track G where
  at_ k:=p.at_ (i+k)
  step k:=p.step (i+k)
  move k:=by rw [←add_assoc,p.move]

def backward (i:ℤ):Track G where
  at_ k:=p.at_ (i-k)
  step k:=(p.step (i-k-1))⁻¹
  move k:=by
    have eq:=p.move (i-k-1)
    rw [sub_add_cancel] at eq
    change p.at_ (i-(k+1))=p.at_ (i-k)*(p.step (i-k-1))⁻¹
    rw [eq,mul_inv_cancel_right,show i-(k+1)=i-k-1 by omega]

def viewed (i:ℤ):Bool→Track G | true=>p.shifted i | false=>p.backward i
def orient:Bool→ℤ | true=>1 | false=> -1
theorem location (i:ℤ) (b:Bool) (k:ℤ):(p.viewed i b).at_ k=p.at_ (i+orient b*k):=by
  cases b <;>simp [viewed,shifted,backward,orient,sub_eq_add_neg]
theorem viewed_period (i:ℤ) (b:Bool) (n:ℕ) (freq:Function.Periodic p.step (n:ℤ)):
    Function.Periodic (p.viewed i b).step (n:ℤ):=by
  intro k
  cases b with
  | true=>change p.step (i+(k+n))=p.step (i+k);rw [←add_assoc,freq]
  | false=>
    change (p.step (i-(k+n)-1))⁻¹=(p.step (i-k-1))⁻¹
    apply congrArg Inv.inv
    have eq:=freq (i-(k+n)-1)
    rw [show i-(k+(n:ℤ))-1+n=i-k-1 by omega] at eq
    exact eq.symm

/-- Any phase and either orientation are allowed, including two
different positions on the same lifted cyclic word. -/
theorem overlap (i j:ℤ) (b c:Bool) (n:ℕ) (pos:0<n)
    (pperiod:Function.Periodic p.step (n:ℤ)) (qperiod:Function.Periodic q.step (n:ℤ))
    (h:G) (atStart:h*p.at_ i=q.at_ j)
    (match_:∀k:Fin n,(p.viewed i b).step k.val=(q.viewed j c).step k.val):
    ∀k:ℤ,h*p.at_ (i+orient b*k)=q.at_ (j+orient c*k):=by
  have eq:=periodic_window n pos (p.viewed_period i b n pperiod) (q.viewed_period j c n qperiod) match_
  intro k
  rw [←p.location,←q.location]
  exact extend _ _ h (by simpa [location] using atStart) eq k

#print axioms overlap
end Track
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
