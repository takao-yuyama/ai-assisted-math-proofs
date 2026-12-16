import WNSurfaceGraphRibbonCycles
import WNSurfaceGraphSeamBalance
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open Function
variable {U T P:Type} [Finite U] [Finite T]
variable (s:Equiv.Perm U) (proj:U→T) (port:T→P)

noncomputable def portAt (c:Cycles s) := port (proj (base s c))
abbrev Fiber (f:U→P) (p:P) := {u:U // f u=p}
noncomputable def splitFiber {B A P:Type} (f:B→A) (g:A→P) (p:P) :
    Fiber (g∘f) p ≃ (a:Fiber g p) × Fiber f a.val where
  toFun u:=⟨⟨f u.val,u.property⟩,⟨u.val,rfl⟩⟩
  invFun a:=⟨a.2.val,(congrArg g a.2.property).trans a.1.property⟩
  left_inv _:=rfl
  right_inv := by rintro ⟨⟨x,hx⟩,⟨y,e⟩⟩; change f y=x at e; subst x; rfl

theorem sum_fibers {B A P:Type} [Fintype A] [Finite B] (f:B→A) (g:A→P) (p:P) [DecidablePred (fun i=>g i=p)] :
    Nat.card (Fiber (g∘f) p)=∑a:Fiber g p,Nat.card (Fiber f a.val) := by
  rw [Nat.card_congr (splitFiber f g p),Nat.card_sigma]

include s in
theorem cycle_positions (c:Cycles s) : Nat.card (Fiber (classOf s) c)=clock s c := by
  let e:Fin (clock s c)→Fiber (classOf s) c:=fun i=>⟨tick s ⟨c,i⟩,tick_class s _⟩
  have one:Function.Bijective e := by
    constructor
    · intro i j eq
      have both : (⟨c,i⟩:(c:Cycles s)×Fin (clock s c))=⟨c,j⟩ := (tick_bijective s).injective (congrArg Subtype.val eq)
      exact eq_of_heq (Sigma.mk.inj both).2
    · intro u; obtain ⟨⟨v,i⟩,hi⟩:=(tick_bijective s).surjective u.val
      obtain rfl:v=c := (tick_class s ⟨v,i⟩).symm.trans ((congrArg (classOf s) hi).trans u.property)
      exact ⟨i,Subtype.ext hi⟩
  simpa using (Nat.card_congr (Equiv.ofBijective e one)).symm

/-- The degrees of all boundary elevations over a given target component
sum to the common number of sheets. No transitivity of the upstairs
boundary permutation is required. -/
theorem total_degrees (n:ℕ) (sheets:∀t,Nat.card (Fiber proj t)=n)
    (degree:Cycles s→ℕ) (size:P→ℕ) (positive:∀p,0<size p) (width:∀p,Nat.card (Fiber port p)=size p)
    (constant:∀u,port (proj u)=portAt s proj port (classOf s u))
    (laps:∀c,clock s c=degree c*size (portAt s proj port c)) (p:P) :
    let _:=Fintype.ofFinite (Cycles s)
    WellNestedWordProblem.SurfaceGraph.Seam.total (portAt s proj port) degree p=n := by
  classical
  let _:=Fintype.ofFinite T
  let _:=Fintype.ofFinite (Cycles s)
  have eq : port∘proj=portAt s proj port∘classOf s := funext constant
  have tagged:=sum_fibers proj port p
  rw [eq,sum_fibers (classOf s) (portAt s proj port),Finset.sum_congr rfl (fun j _=>cycle_positions s j.val)] at tagged
  simp only [sheets,Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card,width] at tagged
  have sizes (j:Fiber (portAt s proj port) p) : clock s j.val=degree j.val*size p := by rw [laps,j.property]
  simp only [sizes,←Finset.sum_mul] at tagged
  exact Nat.eq_of_mul_eq_mul_right (positive p) (tagged.trans (Nat.mul_comm _ _))

#print axioms total_degrees
end WellNestedWordProblem.SurfaceGraph.Ribbon
