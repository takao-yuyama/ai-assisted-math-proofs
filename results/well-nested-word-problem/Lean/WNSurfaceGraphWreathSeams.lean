import WNSurfaceGraphSheetOrbits
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic
/-! A lift of a seam generator through a wreath product is determined
by one lamp value on each orbit of the attaching element. -/
namespace WellNestedWordProblem.SurfaceGraph.Count
open RegularWreathProduct WellNestedWordProblem.SurfaceGraph.Schreier
variable {Q L:Type} [Group Q] [Group L]

theorem propagate {u v a b:L ≀ᵣ Q} (same:u.right=v.right)
    (hu:u*a=b*u) (hv:v*a=b*v) (q:Q) :
    u.left q=v.left q ↔ u.left (b.right⁻¹*q)=v.left (b.right⁻¹*q) := by
  have left := congrArg (fun z:L ≀ᵣ Q=>z.left q) hu
  have right := congrArg (fun z:L ≀ᵣ Q=>z.left q) hv
  change u.left q*a.left (u.right⁻¹*q)=b.left q*u.left (b.right⁻¹*q) at left
  change v.left q*a.left (v.right⁻¹*q)=b.left q*v.left (b.right⁻¹*q) at right
  rw [same] at left
  constructor
  · intro test; rw [test] at left
    exact mul_left_cancel (left.symm.trans right)
  · intro test; rw [test] at left
    exact mul_right_cancel (left.trans right.symm)

theorem seam_unique [Finite Q] {u v a b:L ≀ᵣ Q} (same:u.right=v.right)
    (hu:u*a=b*u) (hv:v*a=b*v) (test:∀c:Components b.right,u.left (baseSheet c)=v.left (baseSheet c)) : u=v := by
  apply RegularWreathProduct.ext _ same
  funext q
  obtain ⟨⟨c,n⟩,rfl⟩ := (positions b.right).surjective q
  rw [sheet_at]
  have all (k:ℕ) : u.left ((b.right^k)⁻¹*baseSheet c)=v.left ((b.right^k)⁻¹*baseSheet c) := by
    induction k with
    | zero=>simpa using test c
    | succ k ih=>simpa [pow_succ,mul_assoc] using (propagate same hu hv _).mp ih
  exact all n.val

structure Seams (P V E:Type) [Group P] where
  vertex : V→P
  seam : E→P
  first : E→FreeGroup V
  second : E→FreeGroup V
  attaches : ∀e,seam e*(FreeGroup.lift vertex (first e))=FreeGroup.lift vertex (second e)*seam e
  generates : ∀{D:Type} [Group D] (f g:P→*D),(∀i,f (vertex i)=g (vertex i))→(∀e,f (seam e)=g (seam e))→f=g

namespace Seams
variable {P V E:Type} [Group P] (s:Seams P V E)
def rim (e:E) : P := FreeGroup.lift s.vertex (s.second e)
abbrev Tests (ρ:P→*Q) := (V×Q) ⊕ ((e:E)×Components (ρ (s.rim e)))

noncomputable def record (ρ:P→*Q) (f:P→*L ≀ᵣ Q) : s.Tests ρ→L
  | .inl (i,q)=>(f (s.vertex i)).left q
  | .inr ⟨e,c⟩=>(f (s.seam e)).left (baseSheet c)

private theorem base_cast {a b:Q} (h:a=b) (c:Components a) : baseSheet c=baseSheet (a:=b) (h ▸ c) := by cases h; rfl

theorem faithful [Finite Q] (ρ:P→*Q) (f g:P→*L ≀ᵣ Q)
    (hf:rightHom.comp f=ρ) (hg:rightHom.comp g=ρ) (eq:s.record ρ f=s.record ρ g) : f=g := by
  have coord (x:P) : (f x).right=(g x).right := DFunLike.congr_fun (hf.trans hg.symm) x
  have vertex (i:V) : f (s.vertex i)=g (s.vertex i) :=
    RegularWreathProduct.ext (funext (fun q=>congrFun eq (.inl (i,q)))) (coord _)
  have fixed : f.comp (FreeGroup.lift s.vertex)=g.comp (FreeGroup.lift s.vertex) :=
    FreeGroup.ext_hom _ _ (fun i=>by simpa using vertex i)
  apply s.generates f g vertex
  intro e
  let a:=f (FreeGroup.lift s.vertex (s.first e))
  let b:=f (s.rim e)
  have attachF : f (s.seam e)*a=b*f (s.seam e) := by simpa [a,b,rim] using congrArg f (s.attaches e)
  have fixedAt (w:FreeGroup V) : f (FreeGroup.lift s.vertex w)=g (FreeGroup.lift s.vertex w) := DFunLike.congr_fun fixed w
  have attachG : g (s.seam e)*a=b*g (s.seam e) := by
    simpa [a,b,rim,fixedAt (s.first e),fixedAt (s.second e)]
      using congrArg g (s.attaches e)
  apply seam_unique (coord _) attachF attachG
  have bro : b.right=ρ (s.rim e) := DFunLike.congr_fun hf _
  intro c
  let d:Components (ρ (s.rim e)) := bro ▸ c
  have sheets : baseSheet c=baseSheet d := base_cast bro c
  rw [sheets]; exact congrFun eq (.inr ⟨e,d⟩)

#print axioms faithful
end Seams
end WellNestedWordProblem.SurfaceGraph.Count
