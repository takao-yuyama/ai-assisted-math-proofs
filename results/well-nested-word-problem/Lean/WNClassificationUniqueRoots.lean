import WNGeometryPointStabilizers
import WNGrammarHyperbolicity
import WNMinimalRankSubgroup

namespace WellNestedWordProblem.Classification
open MullerSchupp.CenterGeometry (Marking)
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

section
attribute [local instance] Electric.Combing.toGroup
private theorem geometric_centralizer {K U:Type} [MullerSchupp.GroupComparisons.GroupLaw K] {μ:U→K}
    (m:Marking μ) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w|MullerSchupp.GrammarDifferences.read μ w=1})
    (tf:∀x:K,IsOfFinOrder x→x=1) (a:K) (ne:a≠1):IsCyclic (Subgroup.centralizer {a}) := by
  have ai:Function.Injective (fun z:ℤ=>a^z):=injective_zpow_iff_not_isOfFinOrder.mpr (fun h=>ne (tf _ h))
  obtain ⟨p,_,_,pos,_⟩:=exists_power_poles m C hyp wp a ai
  let H:=Subgroup.centralizer ({a}:Set K)
  have fixes (x:K) (hx:x∈H):boundaryAction m C hyp x p=p:=by
    apply (fixes_power_iff m C hyp ai pos x).mpr
    exact ⟨1,one_pos,by simpa using Subgroup.mem_centralizer_singleton_iff.mp hx⟩
  let _ : Group.IsVirtuallyCyclic H:=point_stabilizer_elementary m C hyp wp H p fixes
  exact CyclicStabilizers.torsionfree_cyclic (G:=H) (torsionfree_preimage tf H.subtype H.subtype_injective)

end

theorem centralizer_cyclic (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w|MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀x:G,IsOfFinOrder x→x=1) (a:G) (ne:a≠1):IsCyclic (Subgroup.centralizer {a}) := by
  obtain ⟨⟨C,hyp⟩,_⟩:=geometric_conclusions m wp
  let R (S:Group G):Prop:=letI:=S; (∀x:G,IsOfFinOrder x→x=1)→∀b:G,b≠1→IsCyclic (Subgroup.centralizer {b})
  have checked:R (Electric.Combing.toGroup G):=geometric_centralizer m C hyp wp
  have eq:Electric.Combing.toGroup G=(inferInstance:Group G):=Group.ext rfl
  exact (congrArg R eq).mp checked tf a ne

/-- Any two equal nonzero powers have the same root in a torsion-free
group with a well-nested word problem. -/
theorem unique_roots (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w|MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀x:G,IsOfFinOrder x→x=1):IsMulTorsionFree G := by
  constructor
  intro n hn a b eq
  change a^n=b^n at eq
  by_cases triv:a^n=1
  · exact (tf a (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,Nat.pos_of_ne_zero hn,triv⟩)).trans
      (tf b (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,Nat.pos_of_ne_zero hn,eq.symm.trans triv⟩)).symm
  let H:=Subgroup.centralizer ({a^n}:Set G)
  let _ : IsCyclic H:=centralizer_cyclic m wp tf (a^n) triv
  let _ : CommGroup H:=IsCyclic.commGroup
  have am:a∈H:=Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl a).pow_right n)
  have bm:b∈H:=Subgroup.mem_centralizer_singleton_iff.mpr (by rw [eq];exact (Commute.refl b).pow_right n)
  have comm:Commute a b:=congrArg Subtype.val (mul_comm (⟨a,am⟩:H) (⟨b,bm⟩:H))
  have kill:(a*b⁻¹)^n=1:=by rw [comm.inv_right.mul_pow,inv_pow,eq,mul_inv_cancel]
  exact mul_inv_eq_one.mp (tf _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,Nat.pos_of_ne_zero hn,kill⟩))

theorem retract_root_closed [IsMulTorsionFree G] {J:Type} [Group J] (f:J→*G) (r:G→*J)
    (section_:Function.LeftInverse r f) {x:G} {n:ℤ} (nz:n≠0) (hit:x^n∈f.range):x∈f.range:=by
  obtain ⟨y,hy⟩:=hit
  refine ⟨r x,(zpow_left_injective nz) ?_⟩
  calc (f (r x))^n=f (r (x^n)):=by rw [map_zpow,map_zpow]
       _=x^n:=by rw [←hy,section_]

#print axioms centralizer_cyclic
#print axioms unique_roots
#print axioms retract_root_closed
end WellNestedWordProblem.Classification
