import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceLoops

/-! The graph of components of two upward-closed parts of a
universal face cover. Every weighting of their intersection
components is the difference of two vertex potentials. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C K:Type} [Preorder C] [Group K] {o:FreeGroupoid C}

def Components {U:Type} [Preorder U] (P:U→Prop) := Quot (fun a b:{u//P u}=>a.val≤b.val)
def classOf {U:Type} [Preorder U] {P:U→Prop} (x:U) (h:P x):Components P:=Quot.mk _ ⟨x,h⟩
def castComponent {U:Type} [Preorder U] {P Q:U→Prop} (f:∀u,P u→Q u) : Components P→Components Q :=
  Quot.lift (fun x:{u//P u}=>classOf x.val (f _ x.property)) (fun _ _ h=>Quot.sound h)

variable (P Q:Site o→Prop) (upP:∀{x y},x≤y→P x→P y) (upQ:∀{x y},x≤y→Q x→Q y)
variable (cover:∀x,P x∨Q x)
abbrev Overlap:=Components (fun x=>P x ∧ Q x)
def leftSide : Overlap P Q→Components P:=castComponent (fun _ h=>h.1)
def rightSide : Overlap P Q→Components Q:=castComponent (fun _ h=>h.2)
variable (w:Overlap P Q→K)

def mark (x:{x//Q x}):K:=by
  classical
  exact if p:P x.val then w (classOf x.val ⟨p,x.property⟩) else 1

theorem mark_at (x:Site o) (px:P x) (qx:Q x):mark P Q w ⟨x,qx⟩=w (classOf x ⟨px,qx⟩):=by classical simp [mark,px]

def trivialRead : Reading {x//P x} K where
  read _:=1
  one _:=rfl
  mul _ _:= (one_mul _).symm

def markRead : Reading {x//Q x} K where
  read {x y} _:=mark P Q w y*(mark P Q w x)⁻¹
  one _:=mul_inv_cancel _
  mul _ _:=by simp [mul_assoc]

theorem marks_fit : Match P Q (trivialRead P) (markRead P Q w) := by
  intro x y px qx py qy h
  change 1=mark P Q w ⟨y,qy⟩*(mark P Q w ⟨x,qx⟩)⁻¹
  rw [mark_at P Q w y py qy,mark_at P Q w x px qx]
  have e:classOf (P:=fun x=>P x ∧ Q x) x ⟨px,qx⟩=classOf y ⟨py,qy⟩:=Quot.sound h
  rw [e,mul_inv_cancel]

include upP upQ cover in
theorem vertex_potentials : ∃left:Components P→K,∃right:Components Q→K,
    ∀e:Overlap P Q,left (leftSide P Q e)=w e*right (rightSide P Q e) := by
  let s:=trivialRead (K:=K) P
  let t:=markRead P Q w
  have fit:Match P Q s t:=marks_fit P Q w
  let r:=merged P Q upP upQ cover s t fit
  let f:=potential r
  have onP {x y:Site o} (px:P x) (h:x≤y): f y=f x:=by
    have eq:=on_join r h
    have a:r.read h=1:=first P Q upP upQ cover s t h px
    rw [a] at eq
    exact (mul_inv_eq_one.mp eq.symm)
  have onQ (x y:{x//Q x}) (h:x.val≤y.val): (mark P Q w x)⁻¹*f x.val=(mark P Q w y)⁻¹*f y.val:=by
    have eq:=on_join r h
    have a:r.read h=mark P Q w y*(mark P Q w x)⁻¹:=second P Q upP upQ cover s t fit h x.property
    rw [a] at eq
    have val: f y.val=mark P Q w y*(mark P Q w x)⁻¹*f x.val :=
      (eq_mul_inv_iff_mul_eq.mp eq).symm
    rw [val]; simp [mul_assoc]
  refine ⟨Quot.lift (fun x:{x//P x}=>f x.val) (fun x _ h=>(onP x.property h).symm),
    Quot.lift (fun x:{x//Q x}=>(mark P Q w x)⁻¹*f x.val) onQ,?_⟩
  intro e
  induction e using Quot.ind with
  | _ x=>
    change f x.val=w (classOf x.val x.property)*((mark P Q w ⟨x.val,x.property.2⟩)⁻¹*f x.val)
    rw [mark_at P Q w x.val x.property.1 x.property.2,mul_inv_cancel_left]

#print axioms vertex_potentials
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

