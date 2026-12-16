import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.Category.Preorder

/-! A collection of peripheral face categories joined to discrete
black sites by individual attaching edges. Each mixed face arrow
has a unique attaching edge. An arbitrary red diagram and
arbitrary maps on the attaching edges extend to the whole category. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Attachments
open CategoryTheory
noncomputable section
variable {B R U D:Type} [Preorder R] [Category D]

structure Ports (B R U:Type) [Preorder R] where
  src:U→B
  dst:U→R
  unique:∀{u v:U},src u=src v→∀r,dst u≤r→dst v≤r→u=v

variable (A:Ports B R U)
def Sites (_:Ports B R U):= B⊕R

def before : Sites A→Sites A→Prop
  | .inl b,.inl c=>b=c
  | .inl b,.inr r=>∃u,A.src u=b ∧ A.dst u≤r
  | .inr _,.inl _=>False
  | .inr r,.inr s=>r≤s

instance instPreorderSites : Preorder (Sites A) where
  le:=before A
  le_refl x:=by cases x with | inl=>rfl | inr=>exact le_rfl
  le_trans x y z:=by
    cases x <;> cases y <;> cases z <;> simp only [before]
    · exact Eq.trans
    · rintro rfl h; exact h
    · exact fun _ h=>h.elim
    · rintro ⟨u,e,h⟩ k; exact ⟨u,e,h.trans k⟩
    · exact fun h=>h.elim
    · exact fun h=>h.elim
    · exact fun _ h=>h.elim
    · exact le_trans

abbrev black (b:B) : Sites A:=.inl b
abbrev red (r:R) : Sites A:=.inr r
def redFunctor : R⥤Sites A:=(show Monotone (red A) from fun _ _ h=>h).functor
theorem attaches (u:U) : black A (A.src u)≤red A (A.dst u):=⟨u,rfl,le_rfl⟩

variable (F:R⥤D) (b:B→D) (f:∀u,b (A.src u) ⟶ F.obj (A.dst u))

def target : Sites A→D:=Sum.elim b F.obj

def glued (r:R) {x:B} {u:U} (e:A.src u=x) (h:A.dst u≤r) : b x ⟶ F.obj r :=
  eqToHom (congrArg b e.symm) ≫ f u ≫ F.map (homOfLE h)

theorem glued_irrel (r:R) {x:B} {u v:U} (e:A.src u=x) (h:A.dst u≤r) (k:A.src v=x) (j:A.dst v≤r) :
    glued A F b f r e h=glued A F b f r k j := by
  obtain rfl:=A.unique (e.trans k.symm) r h j
  rfl

noncomputable def arrows (x y:Sites A) (h:x≤y):target A F b x ⟶ target A F b y:=
  match x,y with
  | .inl _,.inl _=>eqToHom (congrArg b h)
  | .inl _,.inr r=>glued A F b f r h.choose_spec.1 h.choose_spec.2
  | .inr _,.inl _=>False.elim h
  | .inr _,.inr _=>F.map (homOfLE h)

theorem mixed {x:B} {r:R} (h:black A x≤red A r) (u:U) (e:A.src u=x) (j:A.dst u≤r) :
    arrows A F b f _ _ h=glued A F b f r e j :=
  glued_irrel A F b f r h.choose_spec.1 h.choose_spec.2 e j

def extend : Sites A⥤D where
  obj:=target A F b
  map {x y} h:=arrows A F b f x y (leOfHom h)
  map_id x:=by
    cases x with
    | inl x=>rfl
    | inr r=>exact F.map_id r
  map_comp {x y z} h k:=by
    have xy:=leOfHom h
    have yz:=leOfHom k
    change arrows A F b f x z (xy.trans yz)=arrows A F b f x y xy ≫ arrows A F b f y z yz
    cases x with
    | inl x=>cases y with
      | inl y=>
        obtain rfl:=show x=y from xy
        exact (Category.id_comp _).symm
      | inr y=>cases z with
        | inl z=>exact False.elim yz
        | inr z=>
          obtain ⟨u,e,j⟩:=xy
          have outer:∃v,A.src v=x ∧ A.dst v≤z:=⟨u,e,j.trans yz⟩
          have inner:∃v,A.src v=x ∧ A.dst v≤y:=⟨u,e,j⟩
          change glued A F b f z outer.choose_spec.1 outer.choose_spec.2=
            glued A F b f y inner.choose_spec.1 inner.choose_spec.2 ≫ F.map (homOfLE (show y≤z from yz))
          rw [glued_irrel A F b f z outer.choose_spec.1 outer.choose_spec.2 e (j.trans yz),
            glued_irrel A F b f y inner.choose_spec.1 inner.choose_spec.2 e j]
          simp only [glued,Category.assoc,←Functor.map_comp]
          rfl
    | inr x=>cases y with
      | inl y=>exact False.elim xy
      | inr y=>cases z with
        | inl z=>exact False.elim yz
        | inr z=>exact F.map_comp _ _

@[simp] theorem on_port (u:U) : (extend A F b f).map (homOfLE (attaches A u))=f u := by
  change arrows A F b f (black A (A.src u)) (red A (A.dst u)) (attaches A u)=f u
  rw [mixed A F b f _ u rfl le_rfl]
  simp [glued] <;> rfl

#print axioms extend
#print axioms on_port
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Attachments

