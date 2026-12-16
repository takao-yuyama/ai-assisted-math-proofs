import WNGeometryCyclicProjection
import Mathlib.GroupTheory.Coset.Defs

/-! Minimal ordinary-length representatives of the actual right cosets
of a cyclic subgroup. Edge lifts between adjacent cosets normalize with
a uniformly bounded change of the cyclic footpoint. -/
namespace WellNestedWordProblem.Geometry.Schreier
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

abbrev Vertex (g:G) := Quotient (QuotientGroup.rightRel (Subgroup.zpowers g))
def vertex (g x:G) : Vertex g := Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers g)) x

theorem same_coset (g x y:G) : vertex g x=vertex g y ↔ ∃k:Int,y=g^k*x := by
  have qeq : vertex g x=vertex g y ↔ (QuotientGroup.rightRel (Subgroup.zpowers g)).r x y := ⟨Quotient.exact,Quotient.sound⟩
  rw [qeq,QuotientGroup.rightRel_apply,Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k,e⟩; exact ⟨k,by rw [e]; simp⟩
  · rintro ⟨k,e⟩; exact ⟨k,by rw [e]; simp⟩

private theorem shortest (m:Marking ev) (g:G) (v:Vertex g) :
    ∃x:G,vertex g x=v ∧ ∀y:G,vertex g y=v → (wordDistance m).d 1 x≤(wordDistance m).d 1 y := by
  classical
  let O := wordDistance m
  have available : ∃n:Nat,∃x:G,vertex g x=v ∧ O.d 1 x=n := ⟨_,v.out,Quotient.out_eq v,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec available
  exact ⟨x,hx,fun y hy=>eq ▸ Nat.find_min' available ⟨y,hy,rfl⟩⟩

noncomputable def normal (m:Marking ev) (g:G) (v:Vertex g) := (shortest m g v).choose

theorem normal_coset (m:Marking ev) (g:G) (v:Vertex g) : vertex g (normal m g v)=v :=
  (shortest m g v).choose_spec.1

theorem minimal (m:Marking ev) (g:G) (v:Vertex g) (y:G) (hy:vertex g y=v) :
    (wordDistance m).d 1 (normal m g v)≤(wordDistance m).d 1 y := (shortest m g v).choose_spec.2 y hy

theorem normal_nearest (m:Marking ev) (g:G) (v:Vertex g) (i:Int) :
    (wordDistance m).d 1 (normal m g v)≤(wordDistance m).d (g^i) (normal m g v) := by
  let O := wordDistance m; let x := normal m g v
  have val : vertex g ((g^i)⁻¹*x)=v := by
    rw [←normal_coset m g v]; symm; apply (same_coset g x _).mpr; exact ⟨-i,by rw [zpow_neg]⟩
  have h:=minimal m g v _ val
  have dist : O.d (g^i) x=O.d 1 ((g^i)⁻¹*x) := by simpa using (translated m (g^i)⁻¹ (g^i) x).symm
  rw [dist]; exact h

def Adj (g:G) (ev:T→G) (u v:Vertex g) := ∃(x y:G),vertex g x=u ∧ vertex g y=v ∧ MullerSchupp.Layers.Edge ev x y

theorem normalized_edge (m:Marking ev) (g:G) {u v:Vertex g} (adj:Adj g ev u v) :
    ∃k:Int,(wordDistance m).d (normal m g u) (g^k*normal m g v)≤1 := by
  let O := wordDistance m; let a:=normal m g u; let b:=normal m g v
  obtain ⟨x,y,hx,hy,t,e⟩ := adj
  change y=x*ev t at e
  obtain ⟨i,xi⟩ := (same_coset g a x).mp ((normal_coset m g u).trans hx.symm)
  obtain ⟨j,yj⟩ := (same_coset g b y).mp ((normal_coset m g v).trans hy.symm)
  have intg : g^(-i)*g^j=g^(j-i) := by rw [←zpow_add]; congr 1; omega
  have len:=m.read_le [t]; change m.norm.len (ev t*1)≤1 at len
  have step : O.d x y≤1 := by rw [e]; change m.norm.len (x⁻¹*(x*ev t))≤1; simpa using len
  have shift := translated m (g^(-i)) x y
  rw [xi,yj,←mul_assoc,←mul_assoc,intg,zpow_neg,inv_mul_cancel,one_mul] at shift
  rw [xi,yj] at step
  exact ⟨j-i,shift.le.trans step⟩

theorem bounded_edge_lift (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) (K:Nat)
    (lengths:∀i j,powerLength m g i+powerLength m g j≤powerLength m g (i+j)+K) :
    ∃B:Nat,∀u v:Vertex g,Adj g ev u v → ∃k:Int,(wordDistance m).d 1 (g^k)≤B ∧
      (wordDistance m).d (normal m g u) (g^k*normal m g v)≤1 := by
  let O := wordDistance m
  obtain ⟨B,bound⟩ := bounded_projection m C hyp inj K 2 lengths
  refine ⟨B,?_⟩; intro u v edge
  obtain ⟨k,short⟩ := normalized_edge m g edge
  let x := normal m g u; let y := normal m g v; let h := g^k
  have minY : O.d 1 y≤O.d h⁻¹ y := by simpa [h] using normal_nearest m g v (-k)
  have translate : O.d 1 (h*y)=O.d h⁻¹ y := by simpa using translated m h h⁻¹ y
  have neighbor := O.triangle 1 x (h*y)
  have there := O.triangle h (h*y) x
  have leg : O.d h (h*y)=O.d 1 y := by simpa using translated m h 1 y
  rw [O.symm (h*y) x,leg] at there
  rw [translate] at neighbor
  change O.d x (h*y)≤1 at short
  refine ⟨k,bound x k (normal_nearest m g u) ?_,short⟩
  change O.d h x≤O.d 1 x+2; omega

theorem finite_ball (m:Marking ev) (g:G) (r:Nat) :
    {v:Vertex g | (wordDistance m).d 1 (normal m g v)≤r}.Finite := by
  classical
  let B := (MullerSchupp.Treewidth.finiteBall m 1 r).toFinset
  apply (B.finite_toSet.image (vertex g)).subset
  intro v h; exact ⟨normal m g v,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ r h),normal_coset m g v⟩

#print axioms bounded_edge_lift
end WellNestedWordProblem.Geometry.Schreier
