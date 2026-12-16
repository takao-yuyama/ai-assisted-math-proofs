import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexCore

/-! A chamber is determined by its actual choices on the lifted
walls of a colour. Distinct chambers of the same parity differ
on at least two walls. If those carriers are separated, so are
the corresponding chambers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G:Type} [GroupLaw G] {seeds:List (Set G)} (o:Hull.V seeds) (W:Set (Set G))

def diff (x:Region o):Set (Set G):={u|u∈W ∧ ¬(u∈o.chosen ↔ u∈x.val.chosen)}
theorem finite_diff (x:Region o):(diff o W x).Finite:=by
  apply (((walk_bound x.property.some).1).union ((walk_bound x.property.symm.some).1)).subset
  intro u hu
  change (u∈o.chosen ∧ u∉x.val.chosen) ∨ (u∈x.val.chosen ∧ u∉o.chosen)
  have h:=hu.2
  tauto
def code (x:Region o):Finset (Set G):=(finite_diff o W x).toFinset
theorem in_code (x:Region o) (u:Set G):u∈code o W x ↔ u∈W ∧ ¬(u∈o.chosen ↔ u∈x.val.chosen):=
  (finite_diff o W x).mem_toFinset

def chamber (s:Finset (Set G)):Set (Region o):={v|code o W v=s}
def phase (s:Finset (Set G)):Nat:=s.card%2

theorem two_differences {U:Type} (s t:Finset U) (ne:s≠t) (same:s.card%2=t.card%2):
    ∃u v:U,u≠v ∧ ¬(u∈s ↔ u∈t) ∧ ¬(v∈s ↔ v∈t):=by
  classical
  have existsOne:∃u:U,¬(u∈s ↔ u∈t):=by by_contra! agree;exact ne (Finset.ext agree)
  obtain ⟨u,du⟩:=existsOne
  by_contra! no
  have agree {v:U} (away:u≠v):v∈s ↔ v∈t:=by have h:=no u v away;tauto
  have force (s t:Finset U) (hs:u∈s) (ht:u∉t) (ag:∀v,u≠v→(v∈s ↔ v∈t)):s.card=t.card+1:=by
    have eq:s=insert u t:=by
      ext v
      by_cases e:u=v
      · subst v;simp [hs]
      · simp [Ne.symm e,ag v e]
    rw [eq,Finset.card_insert_of_notMem ht]
  by_cases hs:u∈s
  · have ht:u∉t:=fun ht=>du ⟨fun _=>ht,fun _=>hs⟩
    have :=force s t hs ht (fun v h=>agree h);omega
  · have ht:u∈t:=by by_contra miss;exact du ⟨fun h=>(hs h).elim,fun h=>(miss h).elim⟩
    have :=force t s ht hs (fun v h=>(agree h).symm);omega

def border (U:Set G):Set (Region o):={x|∃y:Region o,(dualGraph seeds).Adj x.val y.val ∧ ¬(U∈x.val.chosen ↔ U∈y.val.chosen)}

theorem hits_wall {U:Set G} (a:Arc (regionDistance o)) (different:¬(U∈a.first.val.chosen ↔ U∈a.last.val.chosen)):
    ∃i≤a.n,a.v i∈border o U:=by
  have differing:∃i<a.n,¬(U∈(a.v i).val.chosen ↔ U∈(a.v (i+1)).val.chosen):=by
    by_contra! agree
    have propagate (k) (hk:k≤a.n):(U∈a.first.val.chosen ↔ U∈(a.v k).val.chosen):=by
      induction k with | zero=>rfl | succ k ih=>exact (ih (by omega)).trans (agree _ (by omega))
    exact different (propagate a.n (le_refl _))
  obtain ⟨i,hi,neq⟩:=differing
  have adj:(dualGraph seeds).Adj (a.v i).val (a.v (i+1)).val:=SimpleGraph.dist_eq_one_iff_adj.mp (by
    change (regionDistance o).d (a.v i) (a.v (i+1))=1;rw [a.iso _ _ (by omega) hi];omega)
  exact ⟨i,hi.le,a.v (i+1),adj,neq⟩

theorem black_separation (S:Nat) (spread:∀u∈W,∀v∈W,u≠v→∀p∈border o u,∀q∈border o v,S<(regionDistance o).d p q)
    {s t:Finset (Set G)} (ne:s≠t) (parity:phase s=phase t):
    ∀x∈chamber o W s,∀y∈chamber o W t,S < (regionDistance o).d x y:=by
  intro x xs y yt
  obtain ⟨a,a0,a1,n⟩:=region_geodesic o x y
  obtain ⟨u,v,neq,du,dv⟩:=two_differences s t ne parity
  have wall (z:Set G) (d:¬(z∈s ↔ z∈t)):z∈W ∧ ¬(z∈a.first.val.chosen ↔ z∈a.last.val.chosen):=by
    change code o W x=s at xs
    change code o W y=t at yt
    rw [←xs,←yt,in_code,in_code] at d
    rw [a0,a1];tauto
  obtain ⟨uw,fg⟩:=wall u du
  obtain ⟨vw,hg⟩:=wall v dv
  obtain ⟨i,hi,hu⟩:=hits_wall o a fg
  obtain ⟨j,hj,hv⟩:=hits_wall o a hg
  have long:=spread u uw v vw neq _ hu _ hv
  rcases Nat.le_total i j with ord|ord
  · rw [a.iso _ _ ord hj] at long;omega
  · rw [(regionDistance o).symm,a.iso _ _ ord hi] at long;omega

#print axioms black_separation
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers

