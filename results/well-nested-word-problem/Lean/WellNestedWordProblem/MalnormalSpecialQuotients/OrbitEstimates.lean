import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalHullOrbits
import WellNestedWordProblem.CubicalGeometry.LinkFiniteBalls
import WNGeometryOrdinary

/-! Uniform coarse orbit estimates from the finite vertex-orbit and
finite stabilizer hypotheses in the connected cubical model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

@[instance_reducible] def orientationAction (seeds:List (Set G)) : MulAction G (V seeds) where
  smul:=translateChoice
  one_smul:=translateChoice_one
  mul_smul g h x:=(translateChoice_mul g h x).symm

theorem orbit_difference (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (g h:G) :
    (dualGraph seeds).dist (translateChoice g o) (translateChoice h o)=(dualGraph seeds).dist o (translateChoice (g⁻¹*h) o) := by
  simpa only [translateChoice_mul,mul_inv_cancel_left] using translated_distance g (conn (g⁻¹*h))

theorem orbit_lipschitz (m:Marking ev) (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) :
    ∃L:Nat,∀g h:G,(dualGraph seeds).dist (translateChoice g o) (translateChoice h o)≤L*(wordDistance m).d g h := by
  classical
  let X:=dualGraph seeds
  let norm (g:G):=X.dist o (translateChoice g o)
  let L:=m.letters.toFinset.sup (fun a=>norm (ev a))
  have words (w:List T):norm (read ev w)≤L*w.length:=by
    induction w with
    | nil => change X.dist o (translateChoice 1 o)≤L*0; simp [translateChoice_one]
    | cons a w ih =>
      have one:norm (ev a)≤L:=Finset.le_sup (f:=fun a=>norm (ev a)) (List.mem_toFinset.mpr (m.all a))
      have tr:=(conn (ev a)).dist_triangle_left (translateChoice (ev a*read ev w) o)
      rw [orbit_difference o conn,inv_mul_cancel_left] at tr
      change norm (ev a*read ev w)≤norm (ev a)+norm (read ev w) at tr
      exact (tr.trans (Nat.add_le_add one ih)).trans_eq (by simp [List.length_cons,Nat.mul_succ,Nat.add_comm])
  refine ⟨L,?_⟩
  intro g h
  obtain ⟨w,eq,len⟩:=m.shortest (g⁻¹*h)
  rw [orbit_difference o conn]
  change norm (g⁻¹*h)≤L*m.norm.len (g⁻¹*h)
  simpa only [eq,len] using words w

theorem orbit_dense (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (F:Finset (V seeds)) (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F) :
    ∃A:Nat,∀v,(dualGraph seeds).Reachable o v→∃g:G,(dualGraph seeds).dist v (translateChoice g o)≤A := by
  classical
  let X:=dualGraph seeds
  let A:=F.sup (fun v=>X.dist v o)
  refine ⟨A,?_⟩
  intro v reach
  obtain ⟨g,rep⟩:=cocompact v reach
  have reach':=reach.symm.trans (conn g⁻¹)
  have eq:=translated_distance g reach'
  rw [translateChoice_mul,mul_inv_cancel,translateChoice_one] at eq
  exact ⟨g⁻¹,eq ▸ Finset.le_sup (f:=fun v=>X.dist v o) rep⟩

theorem orbit_proper (m:Marking ev) (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (finiteBalls:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite) (r:Nat) :
    ∃B:Nat,∀g h:G,(dualGraph seeds).dist (translateChoice g o) (translateChoice h o)≤r→(wordDistance m).d g h≤B := by
  classical
  letI:=orientationAction seeds
  have fin:Finite (MulAction.stabilizer G o):=fixed
  have _ := (finiteBalls r).fintype
  have cover := Set.finite_iUnion (fun v:ball o r=>WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters (H:=G) o v.val fin)
  let B:=cover.toFinset.sup m.norm.len
  refine ⟨B,?_⟩
  intro g h upper
  rw [orbit_difference o conn] at upper
  let k:=g⁻¹*h
  have member:translateChoice k o∈ball o r:=⟨conn k,upper⟩
  exact Finset.le_sup (f:=m.norm.len) (cover.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨_,member⟩,rfl⟩))

#print axioms orbit_lipschitz
#print axioms orbit_dense
#print axioms orbit_proper
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

