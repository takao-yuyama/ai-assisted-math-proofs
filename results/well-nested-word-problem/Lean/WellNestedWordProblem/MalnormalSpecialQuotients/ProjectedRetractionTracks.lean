import WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

/-! A canonical retraction tracks only the labels of the input
subgroup. A lift whose common labels support no loops contributes
the trivial map, including after a change of basepoint. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin

variable {L V : Type} [Finite V] {E : L → L → Prop} (D : L → Prop) (X : Local E V)

theorem closed_track_in_restricted_labels (v : V) (g : Artin E)
    (supported : g ∈ inducedSubgroup E D) (closed : (travel X g (v,1)).1 = v) :
    ∃ z : loops (sublocal D X) v, inclusion E D z.val = (travel X g (v,1)).2 := by
  have in_range : g ∈ (inclusion E D).range := (range_eq D).symm ▸ supported
  obtain ⟨a,rfl⟩ := in_range
  obtain ⟨w,c,path,_,read⟩ := all_tracks (sublocal D X) a v
  have match_ := natural D X a (v,1)
  rw [read,one_mul] at match_
  change (w,inclusion E D c) = travel X (inclusion E D a) (v,inclusion E D 1) at match_
  rw [map_one] at match_
  have foot : w = v := (congrArg Prod.fst match_).trans closed
  exact ⟨⟨c,foot ▸ path⟩,congrArg Prod.snd match_⟩

theorem trivial_track_of_no_restricted_loop (v : V) (g : Artin E)
    (supported : g ∈ inducedSubgroup E D) (closed : (travel X g (v,1)).1 = v)
    (no_loops : loops (sublocal D X) v = ⊥) (s : Artin E) :
    travel X g (v,s) = (v,s) := by
  obtain ⟨z,eq⟩ := closed_track_in_restricted_labels D X v g supported closed
  have h : z.val ∈ (⊥ : Subgroup (Artin (graph E D))) := no_loops ▸ z.property
  have trivial : (travel X g (v,1)).2 = 1 :=
    eq.symm.trans (by rw [Subgroup.mem_bot.mp h,map_one])
  obtain ⟨w,c,_,_,read⟩ := all_tracks X g v
  rw [read,one_mul] at closed trivial
  rw [read]
  change w = v at closed
  change c = 1 at trivial
  rw [closed,trivial,mul_one]

private theorem travel_vertex (g : Artin E) (p : V × Artin E) :
    (travel X g p).1 = (actionHom X g).symm p.1 := by
  obtain ⟨y,_,_,eq,read⟩ := all_tracks X g p.1
  change (travel X g (p.1,p.2)).1 = (actionHom X g).symm p.1
  rw [read]
  exact ((actionHom X g).symm_apply_eq.mpr eq.symm).symm

theorem retraction_of_conjugate_with_no_restricted_loop (v : V) (g x : Artin E)
    (supported : x ∈ inducedSubgroup E D)
    (inside : g*x*g⁻¹ ∈ pulledStabilizer X v)
    (no_loops : loops (sublocal D X) (travel X g (v,1)).1 = ⊥) :
    retraction X v ⟨g*x*g⁻¹,inside⟩ = 1 := by
  let p := travel X g (v,1)
  have read := (fixed_tracks X v ⟨g*x*g⁻¹,inside⟩).2 1
  have closed : (travel X (g*x*g⁻¹) (v,1)).1 = v := congrArg Prod.fst read
  rw [travel_mul,travel_mul] at closed
  change (travel X g⁻¹ (travel X x p)).1 = v at closed
  have inverse : (travel X g⁻¹ p).1 = v := congrArg Prod.fst (travel_inverse X g (v,1))
  rw [travel_vertex X g⁻¹] at closed inverse
  have fix : (travel X x p).1 = p.1 :=
    (actionHom X g⁻¹).symm.injective (closed.trans inverse.symm)
  have at_one : (travel X x (p.1,1)).1 = p.1 := by rwa [travel_vertex X x,←travel_vertex X x p]
  have still := trivial_track_of_no_restricted_loop D X p.1 x supported at_one no_loops p.2
  change travel X x p = p at still
  apply Subtype.ext
  change (travel X (g*x*g⁻¹) (v,1)).2 = 1
  rw [travel_mul,travel_mul,show travel X g (v,1) = p from rfl,still]
  exact congrArg Prod.snd (travel_inverse X g (v,1))

end WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction.closed_track_in_restricted_labels
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction.retraction_of_conjugate_with_no_restricted_loop
