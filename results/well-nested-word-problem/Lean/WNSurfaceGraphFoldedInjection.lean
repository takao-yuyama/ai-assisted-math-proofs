import WNSurfaceGraphFoldedPaths
namespace WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E D:Type} [Finite V] {src dst:E→V} {l:E→D} (folded:Folded src dst l) (t:Choice src dst)
noncomputable def letter (e:E) : FreeGroup (NonTree t) := by
  classical exact if h:inTree t e then 1 else FreeGroup.of ⟨e,h⟩
noncomputable def embedding : FreeGroup (NonTree t)→*FreeGroup D :=
  FreeGroup.lift (fun x=>reduced t (spelling (l:=l)) x.val)

theorem generator_read (i:NonTree t) (x:FreeGroup (NonTree t)) :
    track folded (letter t) (embedding (l:=l) t (FreeGroup.of i)) (t.tree.root,x)=(t.tree.root,FreeGroup.of i*x) := by
  classical
  have quiet (e:E) (inside:inTree t e):letter t e=1:=dite_eq_left inside
  have back:track folded (letter t) (gauge t (spelling (l:=l)) (dst i.val))⁻¹ (t.tree.root,x)=(dst i.val,x) := by
    rw [map_inv]; apply (track folded (letter t) (gauge t (spelling (l:=l)) (dst i.val))).symm_apply_eq.mpr; exact (tree_read folded t (letter t) quiet _ x).symm
  have keep:letter t i.val=FreeGroup.of i:=dite_eq_right i.property
  rw [embedding,FreeGroup.lift_apply_of,reduced,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,back,cross_edge,keep]
  exact tree_read folded t _ quiet _ _

theorem word_read (g x:FreeGroup (NonTree t)) :
    track folded (letter t) (embedding (l:=l) t g) (t.tree.root,x)=(t.tree.root,g*x) := by
  induction g using FreeGroup.induction_on generalizing x with
  | one=>simp
  | of i=>exact generator_read folded t i x
  | inv_of i ih=>
    rw [map_inv,map_inv]; apply (track folded (letter t) (embedding (l:=l) t (FreeGroup.of i))).symm_apply_eq.mpr
    simpa using (ih ((FreeGroup.of i)⁻¹*x)).symm
  | mul a b ha hb=>rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]

include folded in
/-- The map from the spanning-tree presentation of a folded graph to
the rose on its edge labels is injective. -/
theorem folded_injective : Function.Injective (embedding (l:=l) t) := by
  intro g h eq
  have one:=congrArg (fun k=>track folded (letter t) k (t.tree.root,1)) eq
  change track folded _ (embedding (l:=l) t g) _=track folded _ (embedding (l:=l) t h) _ at one
  have both:(t.tree.root,g*1)=(t.tree.root,h*1):=(word_read folded t g 1).symm.trans (one.trans (word_read folded t h 1))
  simpa using congrArg Prod.snd both

#print axioms folded_injective
end WellNestedWordProblem.SurfaceGraph.Spanning
