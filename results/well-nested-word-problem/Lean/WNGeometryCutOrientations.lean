import WNGeometryCutHalfspaces
import WNGeometryVertexQuasiconvex

/-! Realizing a nested-wall vertex as a coherent choice from the same
actual group halfspaces. This lets the core criterion for the median
wall graph apply to the simplicial cyclic-wall action. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open Set WellNestedWordProblem.Geometry.RayBoundary MullerSchupp.NestedWallTree
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {f:G→Bool}
variable {raw:∀g u:G,Compatible {x:G | f (g*x)=true} {x:G | f (u*x)=true}}

def seed (f:G→Bool) : List (Set G) := [{x | f x=true}]
def half (w:Wall f) (b:Bool) : Set G := {x | w.val x=b}

theorem neutral (w:Wall f) : w.val 1=false := by obtain ⟨_,g,rfl⟩:=w; simp [flip]

theorem half_ext {w v:Wall f} {a b:Bool} (eq:half w a=half v b) : w=v ∧ a=b := by
  have bits (x:G):w.val x=a ↔ v.val x=b := Set.ext_iff.mp eq x
  have mid:=bits 1; rw [neutral,neutral] at mid
  have ab:a=b := by cases a <;> cases b <;> simp_all
  subst b; refine ⟨Subtype.ext (funext (fun x=>?_)),rfl⟩
  exact (show ∀x y b:Bool,(x=b↔y=b) → x=y by decide) _ _ _ (bits x)

theorem neg_half (w:Wall f) (b:Bool) : (half w b)ᶜ=half w (!b) := by
  ext x; change (w.val x≠b) ↔ w.val x=(!b)
  exact (show ∀x b:Bool,(x≠b) ↔ x=(!b) by decide) _ _

theorem half_at (g:G) (b:Bool) : half (atWall f g) b={x | f (g*x)=(b ^^ f g)} := by
  ext x; exact (show ∀x y b:Bool,((x ^^ y)=b) ↔ x=(b ^^ y) by decide) _ _ _

theorem all_half (U:Set G) : U∈Walls.orbits (seed f) ↔ ∃(w:Wall f) (b:Bool),U=half w b := by
  constructor
  · rintro ⟨A,ha,g,eq|eq⟩ <;> have ae:A={x | f x=true} := by simpa [seed] using ha
    · refine ⟨atWall f g⁻¹,true ^^ f g⁻¹,?_⟩; rw [eq,ae,half_at,MullerSchupp.NestedWallTree.xor_cancel]; rfl
    · refine ⟨atWall f g⁻¹,false ^^ f g⁻¹,?_⟩; rw [eq,ae,half_at,MullerSchupp.NestedWallTree.xor_cancel]
      ext x; change (f (g⁻¹*x)≠true) ↔ f (g⁻¹*x)=false; simp
  · rintro ⟨⟨_,g,rfl⟩,b,rfl⟩
    refine ⟨{x | f x=true},by simp [seed],g⁻¹,?_⟩
    change half (atWall f g) b=_ ∨ half (atWall f g) b=_
    rw [half_at]
    cases e:b ^^ f g with
    | true => left; ext x; change (f (g*x)=true) ↔ f ((g⁻¹)⁻¹*x)=true; rw [inv_inv]
    | false => right; ext x; change (f (g*x)=false) ↔ f ((g⁻¹)⁻¹*x)≠true; simp

def chosen (t:Vertex (system f raw)) : Set (Set G) := {U | ∃w:Wall f,U=half w (t.ori w)}

theorem chosen_half (t:Vertex (system f raw)) (w:Wall f) (b:Bool) :
    half w b∈chosen t ↔ b=t.ori w := by
  constructor
  · rintro ⟨v,eq⟩; obtain ⟨rfl,same⟩:=half_ext eq; exact same
  · rintro rfl; exact ⟨w,rfl⟩

def toOrientation (t:Vertex (system f raw)) : Walls.Orientation (seed f) where
  chosen := chosen t
  contained := by rintro U ⟨w,shape⟩; exact (all_half U).mpr ⟨w,_,shape⟩
  opposite := by
    rintro U h; obtain ⟨w,b,rfl⟩:=(all_half U).mp h
    rw [neg_half,chosen_half,chosen_half]; cases b <;> cases t.ori w <;> decide
  coherent := by
    rintro _ ⟨w,rfl⟩ _ ⟨z,rfl⟩; exact t.consistent w z

theorem shift_half (I:Invariant (system f raw)) (g:G) (w:Wall f) (b:Bool) :
    Walls.shifted g (half w b)=half (pull I g⁻¹ w) (b ^^ w.val g⁻¹) := by
  ext x; change w.val (g⁻¹*x)=b ↔ (system f raw).side (pull I g⁻¹ w) x=_
  rw [pull_side]; exact (show ∀a b c:Bool,a=b ↔ (a ^^ c)=(b ^^ c) by decide) _ _ _

theorem orientation_move (I:Invariant (system f raw)) (g:G) (t:Vertex (system f raw)) (w:Wall f) (b:Bool) :
    half w b∈chosen (move I g t) ↔ Walls.shifted g⁻¹ (half w b)∈chosen t := by
  rw [shift_half I,inv_inv,chosen_half,chosen_half]
  change b=(t.ori (pull I g w) ^^ w.val g) ↔ (b ^^ w.val g)=t.ori (pull I g w)
  exact (show ∀b a c:Bool,b=(a ^^ c) ↔ (b ^^ c)=a by decide) _ _ _

#print axioms orientation_move
end WellNestedWordProblem.Geometry.CyclicWallTree
