import WNGeometrySingletonCuts
import WNGeometryNorthSouth

/-! At a global cut point fixed by a loxodromic element, a side
avoiding its opposite pole contains a smaller nonempty open side whose
distinct translates by that cyclic group are disjoint. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X]

theorem shrinking_closed_union [T2Space X] (K:Nat→Set X) (closed:∀i,IsClosed (K i)) (p:X) (hp:p∈⋃i,K i)
    (shrink:∀U:Set X,IsOpen U→p∈U→∀ᶠ n in atTop,K n⊆U):IsClosed (⋃n,K n):=by
  apply closure_subset_iff_isClosed.mp
  intro z hz;by_contra missing
  have ne:p≠z:=fun eq=>missing (eq ▸ hp)
  obtain ⟨U,V,uo,vo,pu,zv,dis⟩:=t2_separation ne
  obtain ⟨N,narrow⟩:=eventually_atTop.mp (shrink U uo pu)
  let F:=⋃i∈Finset.range N,K i
  have fc:IsClosed F:=(Finset.range N).finite_toSet.isClosed_biUnion (fun i _=>closed i)
  have all:(⋃i,K i)⊆F∪Vᶜ:=by
    rintro x h;obtain ⟨n,hx⟩:=mem_iUnion.mp h
    by_cases old:n<N
    · exact Or.inl (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr old,hx⟩)
    · exact Or.inr (Set.disjoint_left.mp dis (narrow n (by omega) hx))
  rcases closure_minimal all (fc.union vo.isClosed_compl) hz with before|v
  · obtain ⟨i,_,zi⟩:=mem_iUnion₂.mp before;exact missing (mem_iUnion.mpr ⟨i,zi⟩)
  · exact v zv

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem wandering_side {g:G} {p q:Y} (gi:Function.Injective (fun z:Int=>g^z))
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n))
    (U:Set Y) (uo:IsOpen U) (pn:p∉U) (un:U.Nonempty) (uc:IsClosed (insert p U)) (qn:q∉insert p U):
    ∃W:Set Y,W.Nonempty ∧ IsOpen W ∧ IsClosed (insert p W) ∧ W⊆U ∧ ∀n:Nat,0<n→Disjoint (β (g^n) '' W) W:=by
  classical
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let V:=insert p U
  let B (n:Nat):Set Y:=β (g^(n+1)) '' V
  have fp (n:Nat):β (g^n) p=p:=(fixes_power_iff m C hyp gi gp _).mpr ⟨1,by decide,by simpa using ((Commute.refl g).pow_left n).eq⟩
  have Fclosed:IsClosed (⋃n,B n):=by
    apply shrinking_closed_union B (fun n=>(β (g^(n+1))).isClosedMap _ uc) p (mem_iUnion.mpr ⟨0,p,mem_insert _ _,fp 1⟩)
    intro O oo po
    obtain ⟨N,conv⟩:=north_south m C hyp p q gi gp gq O Vᶜ oo po uc.isOpen_compl qn
    apply eventually_atTop.mpr;refine ⟨N,?_⟩
    rintro j nj _ ⟨w,hw,rfl⟩;exact conv (j+1) (by omega) w (fun miss=>miss hw)
  let Z:=⋃n,β (g^(n+1)) '' U
  have big:(⋃n,B n)=insert p Z:=by
    ext z;constructor
    · rintro h;obtain ⟨n,x,xU,rfl⟩:=mem_iUnion.mp h
      rcases xU with eq|inU
      · subst x;exact Or.inl (fp _)
      · exact Or.inr (mem_iUnion.mpr ⟨n,x,inU,rfl⟩)
    · rintro (eq|h)
      · subst z;exact mem_iUnion.mpr ⟨0,p,mem_insert _ _,fp 1⟩
      · obtain ⟨n,x,xU,rfl⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨n,x,Or.inr xU,rfl⟩
  let W:=U\Z
  have openZ:IsOpen Z:=isOpen_iUnion (fun n=>(β (g^(n+1))).isOpenMap _ uo)
  have pz:p∉Z:=by
    rintro mem;obtain ⟨n,x,xU,eq⟩:=mem_iUnion.mp mem
    exact pn ((β (g^(n+1))).injective (eq.trans (fp _).symm) ▸ xU)
  have wo:IsOpen W:=by
    have ew:W=U∩(insert p Z)ᶜ:=by
      ext t
      constructor
      · rintro ⟨u,v⟩
        exact ⟨u,fun h=>h.elim (fun eq=>pn (eq ▸ u)) v⟩
      · rintro ⟨u,v⟩
        exact ⟨u,fun h=>v (Or.inr h)⟩
    rw [ew];exact uo.inter (big ▸ Fclosed).isOpen_compl
  have wc:IsClosed (insert p W):=by
    have ew:insert p W=V∩Zᶜ:=by
      ext t
      constructor
      · rintro (rfl|⟨x,y⟩)
        · exact ⟨Or.inl rfl,pz⟩
        · exact ⟨Or.inr x,y⟩
      · rintro ⟨rfl|x,y⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x,y⟩
    rw [ew];exact uc.inter openZ.isClosed_compl
  obtain ⟨x,xU⟩:=un
  have rev:Function.Injective (fun z:Int=>g⁻¹^z):=by intro i j e;exact gi (by simpa using e)
  have gpp:Shadows m (repr p) (fun n=>(g⁻¹)⁻¹^n):=by simpa only [inv_inv] using gp
  obtain ⟨N,tail⟩:=north_south m C hyp q p rev gq gpp Vᶜ {x}ᶜ uc.isOpen_compl qn isClosed_singleton.isOpen_compl (fun eq=>pn (eq.symm ▸ xU))
  have bound (n:Nat) (hn:N≤n):β (g⁻¹^n) x∉U:=fun h=>tail n hn x (fun f=>f rfl) (Or.inr h)
  let F:=(Finset.range (N+1)).filter (fun n=>β (g⁻¹^n) x∈U)
  have non:F.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa using xU⟩⟩
  let k:=F.max' non;let y:=β (g⁻¹^k) x
  have yU:y∈U:=(Finset.mem_filter.mp (F.max'_mem non)).2
  have fresh:y∉Z:=by
    rintro mem;obtain ⟨j,w,wU,eq⟩:=mem_iUnion.mp mem
    have back:β (g⁻¹^(k+(j+1))) x=w:=by
      rw [Nat.add_comm,pow_add,map_mul,Homeomorph.mul_apply]
      change β (g⁻¹^(j+1)) y=w;rw [←eq,inv_pow,map_inv,Homeomorph.inv_apply,Homeomorph.symm_apply_apply]
    have slow:k+(j+1)<N:=by by_contra! too;exact bound _ too (back.symm ▸ wU)
    have high:=Finset.le_max' F _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),back.symm ▸ wU⟩)
    change k+(j+1)≤k at high;omega
  refine ⟨W,⟨y,yU,fresh⟩,wo,wc,sdiff_subset,?_⟩
  rintro (_|n) pos;· omega
  exact Set.disjoint_left.mpr (fun z ⟨a,ha,eq⟩ hz=>hz.2 (mem_iUnion.mpr ⟨n,a,ha.1,eq⟩))

#print axioms wandering_side
end WellNestedWordProblem.Geometry.RayBoundary
