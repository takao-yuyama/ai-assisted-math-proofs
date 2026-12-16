import WNPlanePowerCoding
import WNPlaneDistinctDirections

/-! In a four-block word the interval from a chosen X up to a chosen
Y contains the whole first visible word, flanked only by powers. Two
accepting words with the same visible parts turn it into a commensurator
element. -/
namespace WNPlane.PowerCoding
open WellNestedMCFG WNPlane.Contexts
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {T G A:Type} [Group G]

def X : Token T := .inl none
def Y : Token T := .inr none
def yw : Token T→ℕ
  | .inr none => 1
  | _ => 0

theorem yw_encode (p:ℕ) (u:List T) (q:ℕ) (v:List T) : WellNestedWordProblem.MCFG.value yw (encode p u q v)=q := by
  have num {D} (f:D→Token T) (h:∀x,yw (f x)=0) (l:List D) : WellNestedWordProblem.MCFG.value yw (l.map f)=0 := by
    induction l with | nil => rfl | cons a b ih => simp [ih,h]
  have rep (t:Token T) (n:ℕ) : WellNestedWordProblem.MCFG.value yw (List.replicate n t)=n*yw t := by
    induction n with | zero => simp | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  simp [encode,rep,yw]
  rw [num _ (fun _ => rfl) u,num _ (fun _ => rfl) v]; omega

theorem pin_run (x:A) (pre suf:List A) (n:ℕ) (l r:List A) (hp:x∉pre) (hs:x∉suf)
    (e:pre++List.replicate n x++suf=l++x::r) :
    ∃i j:ℕ,l=pre++List.replicate i x ∧ r=List.replicate j x++suf := by
  induction pre generalizing l with
  | nil =>
    simp only [List.nil_append] at *
    induction n generalizing l with
    | zero =>
      simp only [List.replicate_zero,List.nil_append] at e
      exact (hs (e ▸ List.mem_append_right _ List.mem_cons_self)).elim
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append] at e
      cases l with
      | nil => exact ⟨0,n,rfl,(List.cons.inj e).2.symm⟩
      | cons h l =>
        obtain ⟨rfl,eq⟩ := List.cons.inj e
        obtain ⟨i,j,le,re⟩ := ih l eq
        exact ⟨i+1,j,by rw [le,List.replicate_succ],re⟩
  | cons b pre ih =>
    have ne : b≠x := fun e => hp (e ▸ List.mem_cons_self)
    cases l with
    | nil => exact (ne (List.cons.inj e).1).elim
    | cons h l =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨i,j,le,re⟩ := ih l (fun q => hp (List.mem_cons_of_mem _ q)) eq
      exact ⟨i,j,congrArg (_::·) le,re⟩

theorem marked_interval (p:ℕ) (u:List T) (q:ℕ) (l s r:List (Token T))
    (v0:List T) (eq:encode p u q v0=l++X::(s++Y::r)) :
    ∃i j:ℕ,X::s=List.replicate i X++u.map (fun t => .inl (some t))++List.replicate j Y := by
  let U := u.map (fun t => (Sum.inl (some t):Token T))
  let V := v0.map (fun t => (Sum.inr (some t):Token T))
  have ex : []++List.replicate p X++(U++List.replicate q Y++V)=l++X::(s++Y::r) := by
    simpa [encode,X,Y,U,V,List.append_assoc] using eq
  have absent : X∉U++List.replicate q Y++V := by simp [U,V,X,Y,List.mem_replicate]
  obtain ⟨_,i,_,suffix⟩ := pin_run X [] _ p l _ (by simp) absent ex
  have ey : (List.replicate i X++U)++List.replicate q Y++V=s++Y::r := by
    simpa [List.append_assoc] using suffix.symm
  obtain ⟨j,_,mid,_⟩ := pin_run Y _ _ q s r (by simp [X,Y,U,List.mem_replicate]) (by simp [Y,V]) ey
  exact ⟨i+1,j,by rw [mid,List.replicate_succ]; rfl⟩

theorem compared {a b g v:G} (signed:b=a ∨ b=a⁻¹) (inf:InfiniteOrder a)
    (p q h t:ℕ) (pos:0<h)
    (old:(a^p)⁻¹*g*b^q*v=1) (new:(a^(p+h))⁻¹*g*b^(q+t)*v=1) :
    0<t ∧ g∈ShortCoset.commensuratorSubgroup a := by
  have test (n m:ℕ) (ok:(a^n)⁻¹*g*b^m*v=1) : a^n=g*b^m*v := by
    apply inv_mul_eq_one.mp
    simpa only [mul_assoc] using ok
  have e : a^h=g*b^t*g⁻¹ := by
    apply mul_right_cancel (b:=a^p)
    rw [←pow_add, Nat.add_comm h p,test _ _ new,test _ _ old]
    rw [Nat.add_comm q t,pow_add]; simp only [mul_assoc,inv_mul_cancel_left]
  have ht : 0<t := by
    by_contra! hz
    have eq := e
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,mul_one,mul_inv_cancel] at eq
    exact inf h pos ((natPow_project a h).trans eq)
  refine ⟨ht,h,t,pos,ht,?_⟩
  rw [natPow_project,natPow_project]
  change a^h=(MulAut.conj g a)^t ∨ a^h=((MulAut.conj g a)^t)⁻¹
  rw [←map_pow]
  rcases signed with rfl|rfl
  · exact Or.inl e
  · exact Or.inr (by simpa [inv_pow,mul_assoc] using e)

#print axioms marked_interval
#print axioms compared
end WNPlane.PowerCoding
