import WNGeometryCutVoteWalls
import WNGeometryCyclicWallTree

/-! A global singleton cut in a one-ended torsion-free group with a
well-nested word problem traps two rational poles in its opposite
sides. The trapping element is extracted from comparable actual
translates of the chosen wandering side. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type}

private theorem strictly_nested_from_interval (L:Set (Set X)) (x y:X)
    (inf:{U:Set X | U∈L ∧ ¬(x∈U ↔ y∈U)}.Infinite)
    (comp:∀A∈L,∀B∈L,Compatible A B):∃A∈L,∃B∈L,A⊂B:=by
  classical
  let F:= {U:Set X | U∈L ∧ x∈U ∧ y∉U}
  let R:= {U:Set X | U∈L ∧ y∈U ∧ x∉U}
  have one:F.Infinite ∨ R.Infinite:=by
    by_contra! bad
    apply inf
    apply (bad.1.union bad.2).subset
    rintro U ⟨inL,apart⟩;by_cases h:x∈U
    · exact Or.inl ⟨inL,h,fun yes=>apart ⟨fun _=>yes,fun _=>h⟩⟩
    · exact Or.inr ⟨inL,by_contra fun no=>apart ⟨fun t=>(h t).elim,fun t=>(no t).elim⟩,h⟩
  have pull (a b:X) (I:{U:Set X | U∈L ∧ a∈U ∧ b∉U}.Infinite):∃A∈L,∃B∈L,A⊂B:=by
    obtain ⟨A,⟨ha,aa,ba⟩,B,⟨hb,ab,bb⟩,ne⟩:=I.nontrivial
    rcases comp A ha B hb with dis|incl|incl|all
    · exact (Set.disjoint_left.mp dis aa ab).elim
    · exact ⟨A,ha,B,hb,ssubset_of_subset_of_ne incl ne⟩
    · exact ⟨B,hb,A,ha,ssubset_of_subset_of_ne incl ne.symm⟩
    · exact ((show b∈A∪B from all ▸ mem_univ b).elim ba bb).elim
  exact one.elim (pull x y) (pull y x)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp
local notation "M" => majoritySet m C hyp

theorem global_cut_push [Infinite G] (endG:OneEnded ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ) (t:Triple Y):
    ∃(A:SingletonCut p) (h:G),β h '' A.left⊆A.rightᶜ ∧ β h⁻¹ '' A.right⊆A.leftᶜ:=by
  classical
  let _ : ConnectedSpace Y:=connected_boundary m C hyp endG
  obtain ⟨A,nested,free,wander⟩:=global_cut_wandering_wall m C hyp wp tf p cut
  let U:=A.rightᶜ
  let V:=M t U
  let f:=fun d:G=>(fun z:G=>d*z) ⁻¹' V
  obtain ⟨_,comp,s,many⟩:=interval_from_wall m C hyp endG p A nested free t
  have comp' (a b:G):Compatible (f a) (f b):=by
    have com:=WellNestedWordProblem.Geometry.CyclicWallTree.comp_preimage (comp (b*a⁻¹)) (fun x:G=>a*x)
    simpa [f,V,U,Set.preimage_preimage,Function.comp_def,mul_assoc] using com
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,strict⟩:=strictly_nested_from_interval (range f) 1 (ev s) many
    (by rintro K ⟨v,hv⟩ L ⟨w,hw⟩;rw [←hv,←hw];exact comp' v w)
  have eq (d:G):M t (β d⁻¹ '' U)=f d:=by
    rw [majority_translate];ext k;constructor
    · rintro ⟨v,hv,rfl⟩;change d*(d⁻¹*v)∈V;simpa using hv
    · intro hk;exact ⟨d*k,hk,by simp⟩
  have reg (d:G):interior (closure (β d '' U))=β d '' U:=by
    rw [←(β d).image_closure,←(β d).image_interior,A.regular_side]
  have inside:β a⁻¹ '' U⊂β b⁻¹ '' U:=by
    refine ssubset_of_subset_of_ne (majority_reflects_inclusion m C hyp (unbounded_of_infinite m) t _ _
      ((β _).isOpenMap _ A.rightClosed.isOpen_compl) (reg _) ?_) ?_
    · rw [eq,eq];exact strict.le
    · intro e;apply strict.ne;rw [←eq,←eq,e]
  let h:=b*a⁻¹
  have small:β h '' U⊂U:=by
    have z:=(β b).injective.image_strictMono inside
    change β b '' (β a⁻¹ '' U)⊂β b '' (β b⁻¹ '' U) at z
    rw [image_image,show (fun x:Y=>β b (β a⁻¹ x))=⇑(β h) from by rw [show h=b*a⁻¹ from rfl,map_mul];rfl] at z
    have cancel:β b '' (β b⁻¹ '' U)=U:=by rw [map_inv];exact (β b).image_symm_image U
    rwa [cancel] at z
  have non:h≠1:=by rintro e;rw [e,map_one] at small;exact small.ne (image_id _)
  have moved:β h p≠p:=by
    intro fix;obtain ⟨v,vu⟩:=A.leftOnly
    have hit:β h v∈β h '' U:=mem_image_of_mem _ vu
    exact Set.disjoint_left.mp (wander h fix non) hit (small.le hit)
  have traps:β h '' A.left⊆U:=by
    have stay:β h '' A.left⊆A.left:=by
      rw [←A.closure_side,(β h).image_closure];exact closure_mono small.le
    have hp:p∈A.left:=by have hh:p∈A.left∩A.right:=A.seam ▸ mem_singleton _;exact hh.1
    have left:β h p∈insert p U:=A.closed_half.symm ▸ stay (mem_image_of_mem _ hp)
    rw [←A.closed_half,image_insert_eq]
    exact insert_subset (left.resolve_left moved) small.le
  refine ⟨A,h,traps,?_⟩
  rintro z ⟨w,wr,rfl⟩ zw
  have both:=traps (mem_image_of_mem (β h) zw)
  rw [map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply] at both
  exact both wr

private theorem attracting_in_trap (p:Y) (A:SingletonCut p) (h:G)
    (gi:Function.Injective (fun z:Int=>h^z)) (r s:Y)
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    (trap:β h '' A.left⊆A.rightᶜ):r∈A.rightᶜ:=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  have pp:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
  have choose:∃x∈A.left,x≠s:=by
    by_cases e:p=s
    · obtain ⟨x,xu⟩:=A.leftOnly
      exact ⟨x,A.closed_half ▸ Or.inr xu,fun same=>xu (same ▸ e ▸ pp.2)⟩
    · exact ⟨p,pp.1,e⟩
  obtain ⟨x,xl,xs⟩:=choose
  have stays (n:Nat):β (h^n) x∈A.left:=by
    induction n with
    | zero => simpa using xl
    | succ n ih =>
      rw [pow_succ',map_mul,Homeomorph.mul_apply]
      exact A.closed_half ▸ Or.inr (trap (mem_image_of_mem _ ih))
  have rl:r∈A.left:=by
    by_contra outside
    obtain ⟨N,away⟩:=north_south m C hyp r s gi hp hn A.leftᶜ {x}ᶜ A.leftClosed.isOpen_compl outside
      isClosed_singleton.isOpen_compl xs.symm
    exact away N le_rfl x (fun a=>a rfl) (stays N)
  have fix:β h r=r:=(fixes_power_iff m C hyp gi hp h).mpr ⟨1,by decide,by simp⟩
  exact fix ▸ trap (mem_image_of_mem _ rl)

include C hyp in
theorem global_cut_separates_poles [Infinite G] (endG:OneEnded ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ) (t:Triple Y):
    ∃(A:SingletonCut p) (h:G),Function.Injective (fun z:Int=>h^z) ∧
      ∃r s:Y,r∈A.rightᶜ ∧ s∈A.leftᶜ ∧ Shadows m (repr r) (fun n=>h^n) ∧
        Shadows m (repr s) (fun n=>h⁻¹^n):=by
  obtain ⟨A,h,pos,neg⟩:=global_cut_push m C hyp endG wp tf p cut t
  have pp:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
  have non:h≠1:=by
    rintro rfl
    have bad:=pos (mem_image_of_mem _ pp.1)
    exact bad (by simpa using pp.2)
  have gi:Function.Injective (fun z:Int=>h^z):=injective_zpow_iff_not_isOfFinOrder.mpr (fun tor=>non (tf h tor))
  obtain ⟨r,s,_,hp,hn⟩:=exists_power_poles m C hyp wp h gi
  have rev:Function.Injective (fun z:Int=>h⁻¹^z):=by intro i j e;exact gi (by simpa using e)
  exact ⟨A,h,gi,r,s,attracting_in_trap m C hyp p A h gi r s hp hn pos,
    attracting_in_trap m C hyp p A.swap h⁻¹ rev s r hn (by simpa only [inv_inv] using hp) neg,hp,hn⟩

#print axioms global_cut_push
#print axioms global_cut_separates_poles
end WellNestedWordProblem.Geometry.RayBoundary
