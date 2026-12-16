import WellNestedWordProblem.MalnormalSpecialQuotients.ChamberVanKampen
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceRestriction

/-! A connected face part with trivial loop group has a
single-valued primitive for every group-valued reading. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C K:Type} [Preorder C] [Group K]

def Primitive (r:Reading C K) (P:C→Prop) (f:{x//P x}→K):Prop:=
  ∀x y:{x//P x},∀h:x.val≤y.val,r.read h*f x=f y

def ConnectedPart (P:C→Prop):Prop:=∀x y:{x//P x},Nonempty (FreeGroupoid.mk x⟶FreeGroupoid.mk y)
def SimplePart (P:C→Prop):Prop:=∀x:{x//P x},Subsingleton (End (FreeGroupoid.mk x))

theorem hom_unique {B:Type} [Groupoid B] {x y:B} (thin:Subsingleton (End x)) (p q:x⟶y):p=q:=by
  apply (cancel_mono (Groupoid.inv q)).mp
  exact thin.elim .. 

theorem local_primitive (r:Reading C K) (P:C→Prop) (connected:ConnectedPart P) (simple:SimplePart P):
    ∃f:{x//P x}→K,Primitive r P f:=by
  classical
  by_cases present:Nonempty {x//P x}
  · let src:=present.some
    let p (x:{x//P x}):FreeGroupoid.mk src⟶FreeGroupoid.mk x:=(connected src x).some
    let T:FreeGroupoid {x//P x}⥤SingleObj K:=fromPart P⋙FreeGroupoid.lift r.functor
    refine ⟨fun x=>(T.map (p x):K),?_⟩
    intro x y h
    let a:=FreeGroupoid.homMk (homOfLE (show x≤y from h))
    have eq:p x≫a=p y:=hom_unique (simple src) _ _
    have f:T.map a=r.read h:=by
      let F:{x//P x}⥤C:=(show Monotone (fun x:{x//P x}=>x.val) from fun _ _ h=>h).functor
      have g:=FreeGroupoid.map_map_homMk F (homOfLE (show x≤y from h))
      exact (congrArg (FreeGroupoid.lift r.functor).map g).trans (FreeGroupoid.lift_map_homMk r.functor _)
    have e:(T.map a:K)*T.map (p x)=T.map (p y):=(T.map_comp (p x) a).symm.trans (congrArg T.map eq)
    rwa [f] at e
  · exact ⟨fun _=>1,fun x=>False.elim (present ⟨x⟩)⟩

theorem simple_of_primitives (all:∀(K:Type) [Group K] (r:Reading C K),∃f:C→K,∀(x y:C) (h:x≤y),r.read h*f x=f y)
    (o:FreeGroupoid C):Subsingleton (End o):=by
  let F:=Frames.transport o
  obtain ⟨f,h⟩:=all (End o) (readOf F)
  let T:=SingleObj.differenceFunctor (fun x:FreeGroupoid C=>f x.as.as)
  have same {x y:FreeGroupoid C} (p:x⟶y):(F.map p:End o)=T.map p:=by
    apply Attachments.all_arrows
    intro u v e
    change (readOf F).read (leOfHom e)=f v*(f u)⁻¹
    exact (eq_mul_inv_iff_mul_eq).mpr (h u v (leOfHom e))
  have zero (p:End o):p=1:=by
    have eq:=same p
    change Frames.value o p=f o.as.as*(f o.as.as)⁻¹ at eq
    rwa [Frames.value_loop,mul_inv_cancel] at eq
  exact ⟨fun p q=>(zero p).trans (zero q).symm⟩

#print axioms local_primitive
#print axioms simple_of_primitives
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

