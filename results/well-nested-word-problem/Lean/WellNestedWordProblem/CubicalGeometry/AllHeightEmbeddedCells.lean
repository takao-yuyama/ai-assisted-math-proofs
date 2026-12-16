import WellNestedWordProblem.CubicalGeometry.FillingQuasiconvexProducts
import WellNestedWordProblem.CubicalGeometry.HeightOneEmbeddedCells
import Mathlib.Data.List.Forall2

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]
variable {F:Family H} {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

omit [Fintype I] in
/-- A two-factor test suffices for checking membership of an arbitrary
bounded element in any one of the original subgroups after filling. -/
theorem ProductsPreserved.membership {m:Marking ev} {f:Filling F K bad} {n:ℕ}
    (p:ProductsPreserved m F f n) (i:I) (g:G) (small:m.norm.len g+1≤n) :
    (QuotientGroup.mk' f.kernel) g∈(H i).map (QuotientGroup.mk' f.kernel) ↔ g∈H i := by
  let π:=QuotientGroup.mk' f.kernel
  refine ⟨?_,fun h=>⟨g,h,rfl⟩⟩
  rintro ⟨x,hx,eq⟩
  let a:H i:=⟨x,hx⟩
  let s:List (Factor H):=[.inl g,.inr ⟨i,a⁻¹⟩]
  obtain ⟨z,parts,killed⟩:=p s (by simpa [s,factorCost] using small) (by
    change g*(x⁻¹*1)∈f.kernel
    rw [mul_one]
    apply (QuotientGroup.eq_one_iff _).mp
    change π (g*x⁻¹)=1
    rw [map_mul,map_inv,show π x=π g from eq,mul_inv_cancel])
  rw [show s=[.inl g,.inr ⟨i,a⁻¹⟩] by rfl,List.forall₂_cons_left_iff] at parts
  obtain ⟨y,vs,hy,pair,rfl⟩:=parts
  obtain ⟨h,tail,hh,end_,rfl⟩:=List.forall₂_cons_left_iff.mp pair
  cases end_
  have eqg:y=g:=hy
  obtain ⟨u,eu,_,_⟩:=hh
  have both:g*h=1:=by simpa [eqg] using killed
  rw [eq_inv_of_mul_eq_one_left both,←eu]
  exact (H i).inv_mem u.property
end WellNestedWordProblem.CubicalGeometry.Depth

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth Classical
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

/-- A sufficiently deep simultaneous filling keeps the individual
vertices of every original cube distinct at every positive height. -/
theorem all_height_embeddings (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (F:Family (fun i:L.cells=>pointGroup i.val)) :
    ∃d:ℕ,∀{K:∀i:L.cells,Subgroup (pointGroup i.val)} {bad:∀c:F.configs,Finset (setwise G c.val)}
    (f:Filling F K bad), FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d → CellsEmbedded seeds f.kernel := by
  classical
  let J:=(i:L.cells)×(i.val×i.val)
  have tests (j:J):=corner_test L j.2.1.val j.2.2.val ((L.good j.1.val j.1.property).2 _ j.2.1.property)
  choose sub elt good using tests
  let M:=Finset.univ.sup (fun j:J=>m.norm.len (elt j)+1)
  obtain ⟨d,all⟩:=product_depth_of_quasiconvex m C hyp qc F M
  refine ⟨d,?_⟩
  intro K bad f deep c hc a ha b hb n hn moves
  obtain ⟨t,mem⟩:=L.cover c hc
  let i:L.cells:=⟨_,mem⟩
  let x:i.val:=⟨translateChoice t a,Finset.mem_image_of_mem _ ha⟩
  let y:i.val:=⟨translateChoice t b,Finset.mem_image_of_mem _ hb⟩
  let j:J:=⟨i,x,y⟩
  let π:=QuotientGroup.mk' f.kernel
  have test:=((all f deep).membership (sub j) (elt j) (Finset.le_sup (f:=fun j:J=>m.norm.len (elt j)+1) (Finset.mem_univ j))).mp
  have eq:x.val=y.val:=good j π test (MulAut.conj t n)
    (by rw [QuotientGroup.ker_mk']; exact Subgroup.Normal.conj_mem inferInstance _ hn t)
    (by change translateChoice (MulAut.conj t n) (translateChoice t a)=translateChoice t b
        rw [←moves]; simp [MulAut.conj_apply,translateChoice_mul,mul_assoc])
  simpa [x,y,translateChoice_mul] using congrArg (translateChoice t⁻¹) eq

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.all_height_embeddings
