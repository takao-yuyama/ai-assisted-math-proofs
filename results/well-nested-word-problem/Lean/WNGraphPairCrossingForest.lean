import WNGraphPairFiniteCrossingEdges
import GroupTreeSubdivision

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {B V W I:Type} [DecidableEq B] [Finite B] (b:B→Bool)
variable [MulAction (FreeGroup B) W] (z:W→FreeGroup B)
variable (cyclic:∀e,MulAction.stabilizer (FreeGroup B) e=Subgroup.zpowers (z e))

theorem inverse_ends (g a:FreeGroup B):EqualEnds b g a⁻¹↔EqualEnds b g a:=by
  constructor <;> rintro ⟨n,h⟩ <;> exact ⟨n,fun j hj=>by simpa using (h j hj).symm⟩

include cyclic in
theorem generators_move (infinite:∀e,¬IsOfFinOrder (z e)) (e:W) (x:FreeGroup B):
    z (x•e)=x*z e*x⁻¹ ∨ (z (x•e))⁻¹=x*z e*x⁻¹:=by
  apply (Subgroup.zpowers_eq_zpowers_iff (infinite _)).mp
  rw [←cyclic,MulAction.stabilizer_smul_eq_stabilizer_map_conj,cyclic,MonoidHom.map_zpowers]
  rfl

include cyclic in
/-- A genuine action on a set with finitely many orbits of infinite
cyclic stabilizers has only finitely many edges cut by the two-sided
free-basis partition. No invariance of that partition is assumed. -/
theorem crossing_set_finite [Finite I] (o:I→W) (orbits:∀e,∃(i:I)(x:FreeGroup B),x•o i=e) (infinite:∀e,¬IsOfFinOrder (z e)):
    {e:W|¬EqualEnds b 1 (z e)}.Finite:=by
  have fixed (i:I):z (o i)•o i=o i:=by
    change z (o i)∈MulAction.stabilizer _ (o i)
    rw [cyclic]; exact Subgroup.mem_zpowers _
  apply (Set.finite_iUnion (fun i=>finite_edges b (o i) (z (o i)) (fixed i))).subset
  intro e h
  obtain ⟨i,x,rfl⟩:=orbits e
  apply Set.mem_iUnion.mpr
  refine ⟨i,x,rfl,?_⟩
  intro flat
  have eq:=(conjugate_ends b x (z (o i))).mpr flat
  rcases generators_move z cyclic infinite (o i) x with direct|back
  · exact h (direct.symm ▸ eq)
  · exact h ((inverse_ends b 1 _).mp (back.symm ▸ eq))

def incident (t:Rooted V) (e:Upper t) (v:V):Prop:=e.val=v ∨ t.parent e.val=v

/-- An upper endpoint of a red edge of maximal height cannot carry a
distinct incident red edge. This applies also to non-locally-finite trees. -/
theorem empty_forest (t:Rooted V) (red:Set (Upper t)) (finite:red.Finite)
    (another:∀e∈red,∃d∈red,d≠e ∧ incident t d e.val):red=∅:=by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  let S:=finite.toFinset
  have non:S.Nonempty:=⟨e,finite.mem_toFinset.mpr he⟩
  obtain ⟨m,hm,bound⟩:=Finset.exists_max_image S (fun d=>t.height d.val) non
  obtain ⟨d,hd,diff,side⟩:=another m (finite.mem_toFinset.mp hm)
  rcases side with same|child
  · exact diff (Subtype.ext same)
  · have far:=t.lower d.val d.property
    have below:=bound d (finite.mem_toFinset.mpr hd)
    rw [child] at far;omega

#print axioms crossing_set_finite
#print axioms empty_forest
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
