import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualRetractSeparation
import WNQuasiconvexDetours
import WNGeometryOrdinaryHyperbolicity
import WNGeometryBoundedCancellation

/-! A virtual retract of a finitely generated hyperbolic group is
quasiconvex. The proof builds an explicit coarse retraction from
a finite set of coset representatives and then tracks word geodesics. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def VirtualRetract {A:Type} [Group A] (H:Subgroup A) : Prop := ∃(K:Subgroup A) (_:K.FiniteIndex) (inc:H≤K) (r:K→*H),
    ∀h:H,r (Subgroup.inclusion inc h)=h

private noncomputable def coset (K:Subgroup G) (g:G) : G⧸K:=QuotientGroup.mk g⁻¹

private noncomputable def correct (K:Subgroup G) (g:G) : K :=
  ⟨g*(coset K g).out*(coset K 1).out⁻¹,by
    obtain ⟨a,e⟩:=QuotientGroup.mk_out_eq_mul (s:=K) g⁻¹
    obtain ⟨b,f⟩:=QuotientGroup.mk_out_eq_mul (s:=K) (1:G)⁻¹
    change g*(QuotientGroup.mk g⁻¹:G⧸K).out*(QuotientGroup.mk (1:G)⁻¹:G⧸K).out⁻¹∈K
    rw [e,f]
    simpa using K.mul_mem a.property (K.inv_mem b.property)⟩

private theorem correct_fixed (K:Subgroup G) {g:G} (inside:g∈K) : (correct K g).val=g := by
  have eq:coset K g=coset K 1:=QuotientGroup.eq.mpr (by simpa using inside)
  change g*(coset K g).out*(coset K 1).out⁻¹=g
  rw [eq,mul_inv_cancel_right]

theorem virtual_retract_linear (m:Marking ev) (H:Subgroup G) (vr:VirtualRetract H) :
    ∃L:Nat,LinearPaths (wordDistance m) (H:Set G) L 1 := by
  classical
  obtain ⟨K,idx,inc,r,fixed⟩:=vr
  let B:=(MullerSchupp.Treewidth.finiteBall m 1 1).toFinset
  let form (q:G⧸K) (a:B) (t:G⧸K):=(coset K 1).out*q.out⁻¹*a.val*t.out*(coset K 1).out⁻¹
  let S:={p:(G⧸K)×B×(G⧸K) // form p.1 p.2.1 p.2.2∈K}
  let _ : Fintype S:=Fintype.ofFinite S
  let cost (p:S):=m.norm.len (r ⟨form p.val.1 p.val.2.1 p.val.2.2,p.property⟩).val
  let L:=Finset.univ.sup cost
  let F (g:G):H:=r (correct K g)
  have on {g:G} (h:g∈H) : (F g).val=g:=by
    have eq:correct K g=Subgroup.inclusion inc ⟨g,h⟩:=Subtype.ext (correct_fixed K (inc h))
    exact congrArg Subtype.val ((congrArg r eq).trans (fixed ⟨g,h⟩))
  have step {x y:G} (small:(wordDistance m).d x y≤1) : (wordDistance m).d (F x).val (F y).val≤L:=by
    have mem:x⁻¹*y∈B:=List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 (x⁻¹*y) 1 (by change m.norm.len ((1:G)⁻¹*(x⁻¹*y))≤1; rw [inv_one,one_mul]; exact small))
    let p:=(coset K x,(⟨x⁻¹*y,mem⟩:B),coset K y)
    have eq:form p.1 p.2.1 p.2.2=((correct K x)⁻¹*(correct K y):K).val:=by
      dsimp [p,form,correct]; group
    let c:S:=⟨p,eq ▸ ((correct K x)⁻¹*correct K y).property⟩
    have natural: r ((⟨form p.1 p.2.1 p.2.2,c.property⟩:K))=(F x)⁻¹*(F y):=by rw [show (⟨form p.1 p.2.1 p.2.2,c.property⟩:K)=(correct K x)⁻¹*(correct K y) from Subtype.ext eq,map_mul,map_inv]
    change m.norm.len ((F x).val⁻¹*(F y).val)≤L
    have cc:cost c=m.norm.len ((F x).val⁻¹*(F y).val):=congrArg (fun h:H=>m.norm.len h.val) natural
    exact cc ▸ Finset.le_sup (f:=cost) (Finset.mem_univ c)
  refine ⟨L,?_⟩
  intro h hh k hk
  obtain ⟨a,start,last,len⟩:=OrdinaryHyperbolicity.geodesic m h k
  refine ⟨fun j=>(F (a.v j)).val,a.n,?_,?_,by omega,fun _ _=>(F _).property,?_⟩
  · change (F a.first).val=h; rw [start]; exact on hh
  · change (F a.last).val=k; rw [last]; exact on hk
  · intro j hj; apply step; rw [a.iso j (j+1) (by omega) hj]; omega

theorem virtual_retract_quasiconvex (m:Marking ev) (H:Subgroup G) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (vr:VirtualRetract H) : ∃Q,IsQuasiconvex m H Q := by
  obtain ⟨L,paths⟩:=virtual_retract_linear m H vr
  exact quasiconvex_of_linear_paths C L 1 hyp paths

#print axioms virtual_retract_quasiconvex
end WellNestedWordProblem.MalnormalSpecialQuotients

