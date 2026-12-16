import WellNestedWordProblem.MalnormalSpecialQuotients.AttachingCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Endomorphism

/-! Basepoint frames on groupoids. A chosen path to each accessible
object transports its arrows to endomorphisms of the base. Other
components are sent to the identity. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames
open CategoryTheory
noncomputable section
variable {C:Type} [Groupoid.{0} C]

def connected : Setoid C where
  r x y:=Nonempty (x⟶y)
  iseqv:=⟨fun x=>⟨𝟙 x⟩,fun ⟨f⟩=>⟨Groupoid.inv f⟩,fun ⟨f⟩ ⟨g⟩=>⟨f≫g⟩⟩
abbrev Component (C:Type) [Groupoid.{0} C]:=Quotient (connected (C:=C))
def component (x:C):Component C:=Quotient.mk _ x
def origin (i:Component C):C:=Quotient.out i

theorem same {x y:C} (f:x⟶y):component x=component y:=Quotient.sound ⟨f⟩
theorem reachable (x:C):Nonempty (origin (component x)⟶x):=Quotient.exact (s:=connected (C:=C)) (a:=origin (component x)) (b:=x) (Quotient.out_eq _)
noncomputable def path (x:C):origin (component x)⟶x:=(reachable x).some

def changeBase {x y:C} (p:x⟶y):End y→*End x where
  toFun h:=p≫h≫Groupoid.inv p
  map_one':=by simp
  map_mul' a b:=by simp [End.mul_def]

variable (o:C)
def Seen (x:C):Prop:=Nonempty (o⟶x)
noncomputable def route (x:C) (h:Seen o x):o⟶x := by
  classical
  exact if e:o=x then eqToHom e else h.some

@[simp] theorem route_base (h:Seen o o):route o o h=𝟙 o:=by simp [route]

noncomputable def value {x y:C} (f:x⟶y):End o:=by
  classical
  exact if h:Seen o x then route o x h ≫ f ≫ Groupoid.inv (route o y ⟨route o x h ≫ f⟩) else 1

theorem value_seen {x y:C} (f:x⟶y) (h:Seen o x) (k:Seen o y) : value o f=route o x h≫f≫Groupoid.inv (route o y k) := by classical simp [value,h]

theorem value_unseen {x y:C} (f:x⟶y) (h:¬Seen o x) : value o f=1:=by classical simp [value,h]
theorem value_loop (f:End o):value o f=f:=by
  classical
  simp [value,show Seen o o from ⟨𝟙 o⟩,route]
theorem value_comp {x y z:C} (f:x⟶y) (g:y⟶z) : value o (f≫g)=value o g*value o f:=by
  classical
  by_cases h:Seen o x
  · have k:Seen o y:=⟨route o x h≫f⟩
    have l:Seen o z:=⟨route o y k≫g⟩
    rw [value_seen o _ h l,value_seen o _ k l,value_seen o _ h k]
    simp [End.mul_def]
  · have k:¬Seen o y:=fun ⟨p⟩=>h ⟨p≫Groupoid.inv f⟩
    rw [value_unseen o _ h,value_unseen o _ h,value_unseen o _ k,one_mul]

def transport : C⥤SingleObj (End o) where
  obj _:=SingleObj.star _
  map:=value o
  map_id x:=by
    by_cases h:Seen o x
    · rw [value_seen o _ h h]; simp [SingleObj.id_as_one] <;> rfl
    · exact value_unseen o _ h
  map_comp:=value_comp o

variable {o}
def atBase {G:Type} [Group G] (F:C⥤SingleObj G) (o:C):End o→*G where
  toFun g:=F.map g
  map_one':=F.map_id _
  map_mul' g h:=F.map_comp h g

theorem atBase_transport (o:C) (g:End o):atBase (transport o) o g=g:=value_loop o g

#print axioms atBase_transport
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

