import WNSurfaceGraphTreeGauges
import Mathlib.GroupTheory.PresentedGroup
noncomputable section
namespace WellNestedWordProblem.SurfaceGraph.Presentation
open WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E H:Type} [Group H]

structure Graph (A:V→Type) (E:Type) where
  src : E→V
  dst : E→V
  first : ∀e,A (src e)
  second : ∀e,A (dst e)
  tree : Choice src dst

variable {A:V→Type} [∀v,Group (A v)] (D:Graph A E)
abbrev Names (A:V→Type) (E:Type) := (Σv,A v)⊕E
def element (v:V) (a:A v) : FreeGroup (Names A E) := FreeGroup.of (.inl ⟨v,a⟩)
def letter (e:E) : FreeGroup (Names A E) := FreeGroup.of (.inr e)

inductive Law : FreeGroup (Names A E)→Prop
  | unit (v:V) : Law (element v (1:A v))
  | mult (v:V) (x y:A v) : Law (element v (x*y)*(element v x*element v y)⁻¹)
  | edge (e:E) : Law (element (D.src e) (D.first e)*(letter e*element (D.dst e) (D.second e)*(letter e)⁻¹)⁻¹)
  | tree (e:E) (h:inTree D.tree e) : Law (letter e)

def relators : Set (FreeGroup (Names A E)) := {w | Law D w}
abbrev PiOne := PresentedGroup (relators D)
def inclusion (v:V) : A v→*PiOne D where
  toFun x := PresentedGroup.of (.inl ⟨v,x⟩)
  map_one' := PresentedGroup.one_of_mem (rels:=relators D) (Law.unit v)
  map_mul' x y := by
    apply eq_of_mul_inv_eq_one
    have e := PresentedGroup.one_of_mem (rels:=relators D) (Law.mult (D:=D) v x y)
    simp only [map_mul,map_inv,element] at e; exact e

def edgeGen (e:E) : PiOne D := PresentedGroup.of (.inr e)
theorem attach_eq (e:E) : inclusion D (D.src e) (D.first e)=edgeGen D e*inclusion D (D.dst e) (D.second e)*(edgeGen D e)⁻¹ := by
  apply eq_of_mul_inv_eq_one
  have h := PresentedGroup.one_of_mem (rels:=relators D) (Law.edge (D:=D) e)
  simp only [map_mul,map_inv,element,letter] at h; exact h

structure LocalAction where
  atVertex : ∀v,A v→*H
  cross : E→H
  edge : ∀e,atVertex _ (D.first e)=cross e*atVertex _ (D.second e)*(cross e)⁻¹

variable (d:LocalAction (H:=H) D)
def vert (v:V) : A v→*H := (MulAut.conj (gauge D.tree d.cross v)).toMonoidHom.comp (d.atVertex v)
def move (e:E) := reduced D.tree d.cross e

theorem preserved (e:E) : vert D d _ (D.first e)=move D d e*vert D d _ (D.second e)*(move D d e)⁻¹ := by
  simp only [vert,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,move,reduced,d.edge e]
  group

def acts : Names A E→H
  | .inl ⟨v,x⟩ => vert D d v x
  | .inr e => move D d e

noncomputable def representation : PiOne D→*H := PresentedGroup.toGroup (f:=acts D d) (by
  intro r hr
  change Law D r at hr
  induction hr with
  | unit v => simpa only [element,FreeGroup.lift_apply_of,acts] using (vert D d v).map_one
  | mult v x y => simp [element,acts]
  | edge e => simp [element,letter,acts,preserved D d e]
  | tree e he => simpa only [letter,FreeGroup.lift_apply_of,acts,move] using spanning_one D.tree d.cross e he)

theorem vertex_value (v:V) (x:A v) : representation D d (inclusion D v x)=vert D d v x := PresentedGroup.toGroup.of ..

#print axioms representation
end WellNestedWordProblem.SurfaceGraph.Presentation
