import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierFaithfulness

/-! Van Kampen for the alternating cells before subdivision.
Red sheets can project to overlapping black cubes. Attachment
arrows, with the coordinatewise order on their two endpoints,
provide the individual edge spaces of the incidence forest. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
noncomputable section
variable {C A B K:Type} [Preorder C] [Group K]
variable (kind:C→A⊕B)
def fiber (c:A⊕B) (x:C):Prop:=kind x=c
abbrev Dart (a:A) (b:B):= {u:{x//fiber kind (.inl a) x}×{x//fiber kind (.inr b) x}//u.1.val≤u.2.val}
abbrev graph:=intersectionGraph (fun a b=>Nonempty (Dart kind a b))

variable (r:Reading C K) (f:∀i,{x//fiber kind i x}→K) (prim:∀i,Primitive r (fiber kind i) (f i))
def changeOf {a:A} {b:B} (d:Dart kind a b):K:=
  (f (.inr b) d.val.2)⁻¹*r.read d.property*f (.inl a) d.val.1

include prim in
theorem constant {a:A} {b:B} (d e:Dart kind a b) (path:Relation.EqvGen (fun x y:Dart kind a b=>x≤y) d e):
    changeOf kind r f d=changeOf kind r f e:=by
  induction path with
  | rel d e h=>
    have L:=prim (.inl a) d.val.1 e.val.1 h.1
    have R:=prim (.inr b) d.val.2 e.val.2 h.2
    have rect:r.read e.property*r.read h.1=r.read h.2*r.read d.property:=
      (r.mul h.1 e.property).symm.trans (r.mul d.property h.2)
    unfold changeOf
    rw [←L,←R,mul_inv_rev]
    calc
      _ = (f (.inr b) d.val.2)⁻¹ * ((r.read h.2)⁻¹ * (r.read h.2*r.read d.property)) * f (.inl a) d.val.1 := by group
      _ = _ := by rw [←rect];group
  | refl=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih jh=>exact ih.trans jh

def weight {a:A} {b:B} (e:Nonempty (Dart kind a b)):K:=changeOf kind r f e.some

def voltage:ForestReading.Voltage (graph kind) K where
  label {i j} e:=by
    cases i with
    | inl a=>cases j with | inl _=>exact e.elim | inr b=>exact weight kind r f (a:=a) (b:=b) e
    | inr b=>cases j with | inr _=>exact e.elim | inl a=>exact (weight kind r f (a:=a) (b:=b) e)⁻¹
  reverse {i j} e:=by
    rcases i with a|b <;>rcases j with c|d
    · exact e.elim
    · rfl
    · change _=(_⁻¹)⁻¹;rw [inv_inv]
    · exact e.elim

variable (direction:∀{x y},x≤y→kind x=kind y ∨ ∃a b,kind x=.inl a ∧ kind y=.inr b)
variable (bridges:∀a b,∀d e:Dart kind a b,Relation.EqvGen (fun x y:Dart kind a b=>x≤y) d e)
variable (forest:(graph kind).IsAcyclic)
include direction bridges forest prim in
theorem compatible:∃g:C→K,∀x y (h:x≤y),r.read h*g x=g y:=by
  let edge:=voltage kind r f
  let v:=ForestReading.potential edge
  let g (x:C):=f (kind x) ⟨x,rfl⟩*v (kind x)
  have val (x:C) (i:A⊕B) (p:kind x=i):g x=f i ⟨x,p⟩*v i:=by subst i;rfl
  refine ⟨g,?_⟩
  intro x y h
  rcases direction h with same|⟨a,b,xk,yk⟩
  · rw [val x _ same,val y _ rfl,←mul_assoc,prim (kind y) ⟨x,same⟩ ⟨y,rfl⟩ h]
  · let t:Dart kind a b:=⟨(⟨x,xk⟩,⟨y,yk⟩),h⟩
    have adj:(graph kind).Adj (.inl a) (.inr b):=⟨t⟩
    have step:=ForestReading.edge edge forest adj
    change v (.inr b)=weight kind r f (a:=a) (b:=b) ⟨t⟩*v (.inl a) at step
    have fixed:weight kind r f (a:=a) (b:=b) ⟨t⟩=changeOf kind r f t:=constant kind r f prim _ t (bridges a b _ t)
    rw [fixed] at step
    rw [val x _ xk,val y _ yk,step]
    change _=f (.inr b) ⟨y,yk⟩*((((f (.inr b) ⟨y,yk⟩)⁻¹*r.read h)*f (.inl a) ⟨x,xk⟩)*v (.inl a))
    group

include direction bridges forest in
theorem simple_faces (connected:∀j,ConnectedPart (fiber kind j)) (simple:∀j,SimplePart (fiber kind j))
    (o:FreeGroupoid C):Subsingleton (End o):=by
  apply simple_of_primitives _ o
  intro K _ r
  choose f prim using fun i=>local_primitive r (fiber kind i) (connected i) (simple i)
  exact compatible kind r f prim direction bridges forest

#print axioms simple_faces
end
end WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
