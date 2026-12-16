import WNGeometryCrossingTranslation
import WNGeometryTransverseLifts

/-! The opposite boundary signs are visible after restricting the actual
wall colouring to a subgroup and taking any nonzero positive power of
a conjugated crossing direction. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary MullerSchupp.NestedWallTree Set WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G K T:Type} [GroupLaw G] [GroupLaw K] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem restricted_crossing {p q r s:X} {d:G} (di:Function.Injective (fun j:Int=>d^j))
    (dr:Shadows m (repr r) (fun n=>d^n)) (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (a:G) (cross:Straddles S (α a '' ({r,s}:Set X)))
    (ι:K→*G) (g:K) (b:Nat) (bn:0<b) (shape:ι g=a*d^b*a⁻¹)
    {raw:∀x y:K,Compatible {z:K | (vote m C hyp t S.left∘ι) (x*z)=true} {z:K | (vote m C hyp t S.left∘ι) (y*z)=true}}
    (I:Invariant (system (vote m C hyp t S.left∘ι) raw)) :
    ∀v:Vertex (system (vote m C hyp t S.left∘ι) raw),move I g v≠v := by
  classical
  let orig:=vote m C hyp t S.left
  let f:K→Bool:=orig∘ι
  let w:=atWall f 1
  let t':=t.map (α a⁻¹) (α a⁻¹).injective
  have translate (z:G):orig (z*a⁻¹)=vote m C hyp t' S.left z:=by
    simp only [orig,vote,Triple.two,Triple.map,t',map_mul,Homeomorph.mul_apply]
  obtain ⟨u,N,signs⟩:=opposite_votes m C hyp di dr ds S t' a cross
  have pos (n:Nat):ι (g^n)=a*d^(b*n)*a⁻¹:=by
    rw [map_pow,shape,pow_mul]; exact (map_pow (MulAut.conj a) (d^b) n).symm
  have neg (n:Nat):ι (g⁻¹^n)=a*d⁻¹^(b*n)*a⁻¹:=by
    rw [inv_pow,map_inv,pos,inv_pow,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have no:=no_fixed_of_opposite_tails I g w (u ^^ f 1) N (by
    intro n hn
    change (f (1*g^n) ^^ f 1)=_ ∧ (f (1*g⁻¹^n) ^^ f 1)=_
    simp only [one_mul]
    have large:N≤b*n:=by nlinarith
    have col:f (g^n)=u:=by change orig (ι _)=_; rw [pos,translate]; exact (signs _ large).1
    have inv:f (g⁻¹^n)=!u:=by change orig (ι _)=_; rw [neg,translate]; exact (signs _ large).2
    rw [col,inv]; cases u <;> cases f 1 <;> decide)
  exact fun v fix=>no ⟨v,fix⟩

#print axioms restricted_crossing
end WellNestedWordProblem.Geometry.CyclicWallTree
