import WellNestedWordProblem.MalnormalSpecialQuotients.FacePrimitive
import WellNestedWordProblem.MalnormalSpecialQuotients.ForestReading
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartComponents

/-! A face order covered by simply connected parts with connected
pairwise intersections is simply connected when the intersection
graph is a forest. Vertex potentials glue by integrating their
transition functions along that forest. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C J K:Type} [Preorder C] [Group K]
variable (P:J→C→Prop)

def shared (i j:J) (x:C):Prop:=P i x ∧ P j x
def nerve:SimpleGraph J where
  Adj i j:=i≠j ∧ ∃x,shared P i j x
  symm:=⟨fun _ _ ⟨diff,x,h⟩=>⟨diff.symm,x,h.2,h.1⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩

omit [Group K] in
theorem constant_in_part (A:C→Prop) (connected:ConnectedPart A) (f:{x//A x}→K)
    (along:∀x y:{x//A x},x.val≤y.val→f x=f y) (x y:{x//A x}):f x=f y:=by
  obtain ⟨p⟩:=connected x y
  have e:=Quot.eqvGen_exact (FaceCover.component_of_arrow (A:={z//A z}) p)
  clear p
  change Relation.EqvGen (fun a b:{z//A z}=>a≤b) x y at e
  induction e with
  | rel a b h=>exact along a b h
  | refl=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih jh=>exact ih.trans jh

variable (r:Reading C K) (f:∀i:J,{x//P i x}→K) (primitive:∀i,Primitive r (P i) (f i))

def ratio {i j:J} (x:{u//shared P i j u}):K:=(f j ⟨x.val,x.property.2⟩)⁻¹*f i ⟨x.val,x.property.1⟩

include primitive in
theorem ratio_same (i j:J) (con:ConnectedPart (shared P i j)) (a b:{u//shared P i j u}):
    ratio P f a=ratio P f b:=by
  apply constant_in_part _ con
  intro a b h
  have one:=primitive i ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩ h
  have two:=primitive j ⟨a.val,a.property.2⟩ ⟨b.val,b.property.2⟩ h
  simp only [ratio,←one,←two,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

def transition {i j:J} (edge:(nerve P).Adj i j):K:=ratio P f ⟨edge.2.choose,edge.2.choose_spec⟩

variable (inter:∀i j,(nerve P).Adj i j→ConnectedPart (shared P i j))

include primitive inter in
theorem transition_at {i j:J} (e:(nerve P).Adj i j) (x:C) (left:P i x) (right:P j x):
    transition P f e=(f j ⟨x,right⟩)⁻¹*f i ⟨x,left⟩:=
  ratio_same P r f primitive i j (inter i j e) _ ⟨x,left,right⟩

def connection (primitive:∀i,Primitive r (P i) (f i))
    (inter:∀i j,(nerve P).Adj i j→ConnectedPart (shared P i j)):ForestReading.Voltage (nerve P) K where
  label:=transition P f
  reverse {i j} e:=by
    obtain ⟨x,hx⟩:=e.2
    rw [transition_at P r f primitive inter e.symm x hx.2 hx.1,transition_at P r f primitive inter e x hx.1 hx.2,mul_inv_rev,inv_inv]

variable (covered:∀x,∃i,P i x) (faces:∀{x y},x≤y→∃i,P i x ∧ P i y) (forest:(nerve P).IsAcyclic)
include primitive inter covered faces forest in
theorem glue_primitive:∃g:C→K,∀x y (h:x≤y),r.read h*g x=g y:=by
  classical
  choose piece present using covered
  let con:=connection P r f primitive inter
  let gauge:=ForestReading.potential con
  let g (x:C):=f (piece x) ⟨x,present x⟩*gauge (piece x)
  have at_ (i:J) (x:C) (px:P i x):g x=f i ⟨x,px⟩*gauge i:=by
    by_cases eq:i=piece x
    · subst i;rfl
    · have e:(nerve P).Adj i (piece x):=⟨eq,x,px,present x⟩
      have t:=ForestReading.edge con forest e
      change gauge (piece x)=transition P f e*gauge i at t
      rw [transition_at P r f primitive inter e x px (present x)] at t
      change f (piece x) ⟨x,present x⟩*gauge (piece x)=_
      rw [t,mul_assoc,mul_inv_cancel_left]
  refine ⟨g,?_⟩
  intro x y h
  obtain ⟨i,hx,hy⟩:=faces h
  rw [at_ i x hx,at_ i y hy,←mul_assoc,primitive i ⟨x,hx⟩ ⟨y,hy⟩ h]

include inter covered faces forest in
theorem forest_cover (conn:∀i,ConnectedPart (P i)) (simple:∀i,SimplePart (P i)) (o:FreeGroupoid C):Subsingleton (End o):=by
  apply simple_of_primitives _ o
  intro K _ r
  choose f prim using fun i=>local_primitive r (P i) (conn i) (simple i)
  exact glue_primitive P r f prim inter covered faces forest

#print axioms forest_cover
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

