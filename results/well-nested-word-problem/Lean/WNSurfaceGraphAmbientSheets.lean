import WNSurfaceGraphFoldedComponents
namespace WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E D Z:Type} {src dst:E→V} (t:Choice src dst) (l:E→D)
variable (ρ:FreeGroup D→*Equiv.Perm Z) (v:V→Z)
variable (edge:∀e,ρ (FreeGroup.of (l e)) (v (dst e))=v (src e))

include edge in
theorem deck_gauge (u:V) : ρ (gauge t (spelling (l:=l)) u) (v u)=v t.tree.root := by
  by_cases base:u=t.tree.root
  · subst u; rw [gauge_root,map_one]; rfl
  · have tail:=deck_gauge (t.tree.parent u)
    let e:=t.bond u base
    have eq:=congrArg (fun z:FreeGroup D=>ρ z (v (dst e))) (gauge_bond t (spelling (l:=l)) e ⟨u,base,rfl⟩)
    change ρ (gauge t _ (src e)*FreeGroup.of (l e)) (v (dst e))=ρ (gauge t _ (dst e)) (v (dst e)) at eq
    rw [map_mul,Equiv.Perm.mul_apply,edge] at eq
    rcases t.joins u base with pos|neg
    · change src e=t.tree.parent u ∧ dst e=u at pos; rw [pos.1,pos.2,tail] at eq; exact eq.symm
    · change src e=u ∧ dst e=t.tree.parent u at neg; rw [neg.1,neg.2,tail] at eq; exact eq
termination_by t.tree.height u
decreasing_by have low:=t.tree.lower u base; omega

include edge in
theorem based_fixes (g:FreeGroup (NonTree t)) : ρ (embedding (l:=l) t g) (v t.tree.root)=v t.tree.root := by
  induction g using FreeGroup.induction_on with
  | one=>simp
  | of e=>
    have back:ρ (gauge t (spelling (l:=l)) (dst e.val))⁻¹ (v t.tree.root)=v (dst e.val) := by
      rw [map_inv]; exact (ρ (gauge t _ _)).symm_apply_eq.mpr (deck_gauge t l ρ v edge _).symm
    rw [embedding,FreeGroup.lift_apply_of,reduced,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,back]
    change ρ (gauge t _ _) (ρ (FreeGroup.of (l e.val)) (v (dst e.val)))=_
    rw [edge]; exact deck_gauge t l ρ v edge _
  | inv_of e ih=>rw [map_inv,map_inv]; exact (ρ _).symm_apply_eq.mpr ih.symm
  | mul a b ha hb=>rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha]

#print axioms based_fixes
end WellNestedWordProblem.SurfaceGraph.Spanning
