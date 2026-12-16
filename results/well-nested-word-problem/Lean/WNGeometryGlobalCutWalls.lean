import WNGeometrySingletonOrbits
import WNGeometryWanderingCut

/-! Every global cut of a torsion-free group with a well-nested word
problem gives a nested orbit of genuine boundary sides with trivial
halfspace stabilizer, without any local connectedness assumption. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

def SingletonCut.swap {p:X} (A:SingletonCut p):SingletonCut p:=
  ⟨A.right,A.left,A.rightClosed,A.leftClosed,(union_comm ..).trans A.cover,(inter_comm ..).trans A.seam,A.rightOnly,A.leftOnly⟩

theorem SingletonCut.closed_half {p:X} (A:SingletonCut p):insert p A.rightᶜ=A.left:=by
  have pp:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
  ext x;constructor
  · rintro (rfl|h)
    · exact pp.1
    · exact (show x∈A.left∪A.right from A.cover ▸ mem_univ _).resolve_right h
  · intro xl
    by_cases xr:x∈A.right
    · exact Or.inl (show x∈({p}:Set X) from A.seam ▸ (show x∈A.left∩A.right from ⟨xl,xr⟩))
    · exact Or.inr xr

theorem SingletonCut.front [ConnectedSpace X] {p:X} (A:SingletonCut p):frontier A.rightᶜ={p}:=by
  let U:=A.rightᶜ
  have opens:IsOpen U:=A.rightClosed.isOpen_compl
  have subset:closure U⊆insert p U:=closure_minimal (subset_insert ..) (A.closed_half.symm ▸ A.leftClosed)
  have only:frontier U⊆{p}:=by
    rw [frontier,opens.interior_eq];rintro x ⟨xc,xo⟩;exact (subset xc).resolve_right xo
  have notall:U≠univ:=by
    obtain ⟨q,qn⟩:=A.rightOnly
    intro full
    have inU:q∈U:=full ▸ mem_univ q
    exact qn (A.closed_half ▸ (show q∈insert p U from Or.inr inU))
  obtain ⟨z,zf⟩:=nonempty_frontier_iff.mpr ⟨A.leftOnly,notall⟩
  apply Subset.antisymm only (singleton_subset_iff.mpr ?_)
  exact (show z=p from only zf) ▸ zf

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

private theorem same_seam {p:Y} [ConnectedSpace Y] (A:SingletonCut p) (d:G)
    (same:β d '' A.rightᶜ=A.rightᶜ):β d p=p:=by
  have img:=congrArg frontier same
  rw [←(β d).image_frontier,A.front,image_singleton] at img
  exact singleton_eq_singleton_iff.mp img

theorem global_cut_wandering_wall (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) [ConnectedSpace Y] (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ):
    ∃A:SingletonCut p,(∀d:G,Compatible A.rightᶜ (β d '' A.rightᶜ)) ∧
      (∀d:G,β d '' A.rightᶜ=A.rightᶜ → d=1) ∧
      ∀d:G,β d p=p → d≠1 → Disjoint (β d '' A.rightᶜ) A.rightᶜ:=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  obtain ⟨A⟩:=exists_singleton_cut p cut
  rcases free_or_pole m C hyp wp tf p with free|⟨g,gi,q,pq,gp,gq,spans⟩
  · exact ⟨A,compatible_of_free_cut β A free,fun d eq=>free d (same_seam m C hyp A d eq),
      fun d fix non=>(non (free d fix)).elim⟩
  have choose:∃E:SingletonCut p,q∉E.left:=by
    by_cases outside:q∉A.left
    · exact ⟨A,outside⟩
    · push Not at outside
      refine ⟨A.swap,fun h=>pq ?_⟩
      exact (show q∈({p}:Set Y) from A.seam ▸ (show q∈A.left∩A.right from ⟨outside,h⟩)).symm
  obtain ⟨E,qe⟩:=choose
  let U:=E.rightᶜ
  have pp:p∈E.left∩E.right:=E.seam ▸ mem_singleton _
  have pn:p∉U:=fun x=>x pp.2
  have qn:q∉insert p U:=E.closed_half.symm ▸ qe
  obtain ⟨W,wn,wo,wc,wu,wander⟩:=wandering_side m C hyp gi gp gq U E.rightClosed.isOpen_compl pn E.leftOnly (E.closed_half.symm ▸ E.leftClosed) qn
  have pw:p∉W:=fun h=>pn (wu h)
  have qw:q∉insert p W:=fun h=>qn (h.imp id (fun hi=>wu hi))
  let B:SingletonCut p:={
    left:=insert p W
    right:=Wᶜ
    leftClosed:=wc
    rightClosed:=wo.isClosed_compl
    cover:=by ext x;by_cases h:x∈W <;> simp [h]
    seam:=by ext x;by_cases h:x=p <;> simp [h,pw]
    leftOnly:=by simpa using wn
    rightOnly:=⟨q,qw⟩}
  have side:B.rightᶜ=W:=compl_compl W
  have disjoint (d:G) (fix:β d p=p) (non:d≠1):Disjoint (β d '' W) W:=by
    obtain ⟨k,rfl⟩:=spans d fix
    cases k with
    | ofNat n =>
      have live:n≠0:=fun nil=>non (by simp [nil])
      change Disjoint (β (g^(n:ℤ)) '' W) W
      rw [zpow_natCast]
      exact wander n (Nat.pos_of_ne_zero live)
    | negSucc n =>
      have forward:=wander (n+1) (by omega)
      apply Set.disjoint_left.mpr
      rintro z ⟨x,xw,rfl⟩ zw
      have red:β (g^(n+1)) (β (g^(Int.negSucc n)) x)=x:=by
        rw [zpow_negSucc,map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply]
      exact Set.disjoint_left.mp forward ⟨_,zw,red⟩ xw
  refine ⟨B,translates_compatible_of_stable β B ?_,?_,by rw [side];exact disjoint⟩
  · intro d fix
    by_cases e:d=1
    · subst d;rw [map_one];exact Or.inr (Or.inl (by change B.rightᶜ⊆id '' B.rightᶜ;rw [image_id]))
    · rw [side];exact Or.inl (disjoint d fix e).symm
  · intro d eq;by_contra non
    have two:=disjoint d (same_seam m C hyp B d eq) non
    rw [side] at eq;rw [eq] at two
    obtain ⟨x,xw⟩:=wn
    exact Set.disjoint_left.mp two xw xw

theorem global_cut_free_wall (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) [ConnectedSpace Y] (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ):
    ∃A:SingletonCut p,(∀d:G,Compatible A.rightᶜ (β d '' A.rightᶜ)) ∧
      ∀d:G,β d '' A.rightᶜ=A.rightᶜ → d=1:=by
  obtain ⟨A,nested,free,_⟩:=global_cut_wandering_wall m C hyp wp tf p cut
  exact ⟨A,nested,free⟩

#print axioms global_cut_wandering_wall
#print axioms global_cut_free_wall
end WellNestedWordProblem.Geometry.RayBoundary
