import WNGeometryCyclicWallTree

/-! Majority evaluation takes a compatible orbit of actual boundary
halfspaces to the group wall system used by the simplicial tree. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.RayBoundary Set MullerSchupp.NestedWallTree
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem vote_raw_at (S:Set X) (t:Triple X) (a b:G) (orb:Compatible S (α (a*b⁻¹) '' S)) :
    Compatible {x:G | vote m C hyp t S (a*x)=true} {x:G | vote m C hyp t S (b*x)=true} := by
  classical
  have eq : (α a) ⁻¹' (α (a*b⁻¹) '' S)=(α b) ⁻¹' S := by
    ext x; constructor
    · rintro ⟨z,zs,hz⟩
      rw [map_mul,Homeomorph.mul_apply] at hz
      have e: α b⁻¹ z=x := (α a).injective hz
      have i:=congrArg (α b) e
      rw [←Homeomorph.mul_apply,←map_mul,mul_inv_cancel,map_one] at i
      change z=α b x at i; change α b x∈S; rw [←i]; exact zs
    · intro hz; refine ⟨α b x,hz,?_⟩
      rw [←Homeomorph.mul_apply,←map_mul,inv_mul_cancel_right]
  have comp := comp_preimage orb (α a); rw [eq] at comp
  have set_eq (g:G) : {x:G | vote m C hyp t S (g*x)=true} =
      {x:G | t.two (fun w=>α x w∈(α g) ⁻¹' S)} := by
    ext x; simp only [mem_ofPred_eq,vote,decide_eq_true_eq,mem_preimage,map_mul,Homeomorph.mul_apply]
  rw [set_eq,set_eq]; exact t.compatible (fun g w=>α g w) comp

theorem vote_raw (S:Set X) (orb:∀g:G,Compatible S (α g '' S)) (t:Triple X) (a b:G) :
    Compatible {x:G | vote m C hyp t S (a*x)=true} {x:G | vote m C hyp t S (b*x)=true} :=
  vote_raw_at m C hyp S t a b (orb _)

theorem vote_stable {h:G} (S:Set X)
    (stable:∀k:Int,∀x,α (h^k) x∈S ↔ x∈S) (t:Triple X) (k:Int) (x:G) :
    vote m C hyp t S (h^k*x)=vote m C hyp t S x :=
  vote_coset m C hyp S stable t ((Schreier.same_coset h _ _).mpr ⟨k,rfl⟩)

theorem vote_small {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:X}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (x:G) :
    {v:Schreier.Vertex h | flip (vote m C hyp t S.left) (Schreier.normal m h v) x=true}.Finite := by
  classical
  let u:=t.map (α x) (α x).injective
  have val (g:G) : vote m C hyp t S.left (g*x)=vote m C hyp u S.left g := by
    simp only [vote,Triple.two,Triple.map,u,map_mul,Homeomorph.mul_apply]
  apply (finite_votes m C hyp inj pos neg S u t).subset
  intro v yes eq; change flip _ _ _=true at yes; unfold flip at yes
  rw [val,eq] at yes; simp at yes

#print axioms vote_raw
#print axioms vote_small
end WellNestedWordProblem.Geometry.CyclicWallTree
