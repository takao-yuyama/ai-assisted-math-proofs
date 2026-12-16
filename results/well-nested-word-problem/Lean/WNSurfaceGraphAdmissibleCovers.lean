import WNSurfaceGraphReplicatedCovers
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {L I C:Type} [Fintype L] [Fintype I] {Port Face:L→Type} [∀l,Fintype (Port l)] [∀l,Fintype (Face l)]
variable (at_:∀l,Face l→Port l) (degree:∀l,Face l→ℕ) (sheets:L→ℕ) (d:((l:L)×Port l)→ℕ)
variable (site:((l:L)×Port l)→C) (owner:Copies (Face:=Face) sheets→I) (Q:I→Type) [∀i,Group (Q i)] [∀i,Finite (Q i)]
variable (rim:(j:Copies (Face:=Face) sheets)→Q (owner j))
theorem glue_admissible (K:C→ℕ) (pos:∀c,0<K c)
    (sync:∀j,orderOf (rim j)*liftedDegree at_ degree sheets d j=K (site (liftedPort at_ sheets j)))
    (mass:∀l p,total (at_ l) (degree l) p=sheets l) (dp:∀p,0<d p) (two:∀c,2≤depth (whereAt site d) c) :
    let tag:=portOf (liftedPort at_ sheets) owner (liftCount Q) (quotientLifts sheets owner Q rim)
    ∃r:Equiv.Perm (Lifted owner (liftCount Q) (quotientLifts sheets owner Q rim) × Fin (repeatSize d)),∀b,
      site (tag (r b).1)=site (tag b.1) ∧ direction tag d (r b)≠direction tag d b:=by
  apply glue_decks at_ (fun l f=>2*degree l f) sheets d site owner Q rim (fun c=>2*K c) (fun c=>Nat.mul_pos (by decide) (pos c)) _ _ dp two
  · intro j
    rw [←sync]
    change orderOf (rim j)*(d _*(2*degree _ _))=2*(orderOf (rim j)*(d _*degree _ _))
    ac_rfl
  · intro l p
    classical
    rw [←mass l p,sum_over,sum_over,Finset.mul_sum]
#print axioms glue_admissible
end WellNestedWordProblem.SurfaceGraph.Seam
