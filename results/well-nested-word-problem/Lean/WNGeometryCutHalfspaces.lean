import WNGeometryAxisQuasiconvex
import WNGeometryCyclicWallAction

/-! The edges across either majority halfspace lie at uniformly
bounded distance from its cyclic axis. Consequently both halfspaces
are quasiconvex in the ordinary Cayley graph. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem edge_support (m:Marking ev) {h:G} (f:G→Bool) (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
    (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite) :
    ∃L:Nat,∀b:Bool,∀x y:G,(wordDistance m).d x y=1 → changes x y {z:G | f z=b} →
      ∃k∈Subgroup.zpowers h,(wordDistance m).d x k≤L := by
  classical
  let O:=wordDistance m
  let R (t:T):=((small (ev t)).toFinset).sup (fun v=>O.d 1 (Schreier.normal m h v))
  refine ⟨(m.letters.map R).sum,?_⟩; intro b x y edge switch
  obtain ⟨t,rfl⟩:=OrdinaryHyperbolicity.edge m x y edge
  let v:=Schreier.vertex h x
  have diff:f (x*ev t)≠f x := fun eq=>switch (by change (f x=b) ↔ f (x*ev t)=b; rw [eq])
  have yes:flip f x (ev t)=true := (show ∀a b:Bool,a≠b → (a ^^ b)=true by decide) _ _ diff
  have sm:=label_coset stable (Schreier.normal_coset m h v)
  have mark:flip f (Schreier.normal m h v) (ev t)=true := (congrArg (fun w:Wall f=>w.val (ev t)) sm).trans yes
  have byR:O.d 1 (Schreier.normal m h v)≤R t := Finset.le_sup (f:=fun v=>O.d 1 (Schreier.normal m h v)) ((small (ev t)).mem_toFinset.mpr mark)
  have byL:R t≤(m.letters.map R).sum := List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem (m.all t))
  obtain ⟨k,eq⟩:∃k:Int,x=h^k*Schreier.normal m h v := (Schreier.same_coset h _ _).mp (Schreier.normal_coset m h v)
  refine ⟨h^k,Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩,?_⟩
  have d:O.d x (h^k)=O.d 1 (Schreier.normal m h v) := by rw [O.symm,eq]; simpa using translated m (h^k) 1 (Schreier.normal m h v)
  rw [d]; exact byR.trans byL

theorem cut_quasiconvex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (P:Nat) (qc:IsQuasiconvex m (Subgroup.zpowers h) P) (f:G→Bool) (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
    (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite)
    (onto:Function.Surjective f) :
    ∃Q:Nat,∀b:Bool,SetConvex (wordDistance m) {z:G | f z=b} Q := by
  obtain ⟨L,cross⟩:=edge_support m f stable small
  choose u ub using onto
  let B (b:Bool):=3*L+C+P+(wordDistance m).d 1 (u b)
  have each (b:Bool):SetConvex (wordDistance m) {z:G | f z=b} (B b) := by
    apply halfspace_convex m C hyp (Subgroup.zpowers h) P qc _ (u b) (ub b) _ L (cross b)
    rintro k ⟨j,rfl⟩ x; change f (h^j*x)=b ↔ f x=b; rw [stable]
  refine ⟨max (B false) (B true),?_⟩
  intro b a start finish i hi
  obtain ⟨z,mem,hz⟩:=each b a start finish i hi
  refine ⟨z,mem,hz.trans ?_⟩; cases b
  · exact Nat.le_max_left .. 
  · exact Nat.le_max_right .. 

#print axioms cut_quasiconvex
end WellNestedWordProblem.Geometry.CyclicWallTree
