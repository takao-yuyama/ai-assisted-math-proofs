import ElementaryTAGStepCore

namespace TreeAdjoiningWordProblem.ElementaryTAGSteps
open TreeAdjoiningLanguages.ElementaryTAG
variable {C I T : Type} {g : Grammar C I T}

private theorem plug_assoc (x y z : Live C I T) :
    plug x (plug y z) = plug (plug x y) z := by
  induction z with
  | leaf | hole => rfl
  | beside _ _ ih jh => simp only [plug,ih,jh]
  | node _ _ ih | site _ _ ih => simp only [plug,ih]

private theorem step_under_plug (host : Live C I T) {x y} (d : Step g x y) :
    Step g (plug host x) (plug host y) := by
  induction d with
  | adjoin can => rw [plug_assoc]; exact .adjoin can
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | node _ ih => exact .node ih
  | site _ ih => exact .site ih

private theorem Steps.chain {x y z} (u : Steps g x y) (v : Steps g y z) : Steps g x z := by
  induction u with
  | refl => exact v
  | next h _ ih => exact .next h (ih v)

private theorem Steps.lift {x y} (d : Steps g x y) (ctx : Live C I T → Live C I T)
    (one : ∀ {u v}, Step g u v → Step g (ctx u) (ctx v)) : Steps g (ctx x) (ctx y) := by
  induction d with
  | refl => exact .refl
  | next h _ ih => exact .next (one h) ih

private theorem finished_plug {host target : Live C I T} {x y : Raw C T}
    (h : Finished host x) (a : Finished target y) : Finished (plug host target) (Raw.graft x y) := by
  induction a with
  | leaf => exact .leaf
  | hole => exact h
  | beside _ _ ih jh => exact .beside ih jh
  | node _ ih => exact .node ih
  | site ok _ ih => exact .site ok ih

private theorem siblings {x y : Live C I T} {a b : Raw C T}
    (l : ∃ u, Steps g x u ∧ Finished u a) (r : ∃ v, Steps g y v ∧ Finished v b) :
    ∃ z, Steps g (.beside x y) z ∧ Finished z (.beside a b) := by
  obtain ⟨u,lu,fu⟩ := l
  obtain ⟨v,rv,fv⟩ := r
  exact ⟨_,(lu.lift (fun t => .beside t y) Step.left).chain (rv.lift (.beside u) Step.right),
    .beside fu fv⟩

/-- A big-step derivation can be scheduled as individual adjunctions.
The chosen schedule completes the host's children before inserting the
auxiliary and scheduling adjunctions in it. -/
theorem complete {f} {e : Forest C I T f} {r : Raw C T} (d : Derived g e r) :
    ∃ z, Steps g (encode e) z ∧ Finished z r := by
  induction d with
  | leaf => exact ⟨_,.refl,.leaf⟩
  | before _ _ ih jh | after _ _ ih jh => exact siblings ih jh
  | foot ok => exact ⟨_,.refl,.site ok .hole⟩
  | @footAdj s i a can _ ih =>
    obtain ⟨z,path,fin⟩ := ih
    let host : Live C I T := .hole s.cat
    exact ⟨plug host z,.next (.adjoin can) (path.lift (plug host) (step_under_plug host)),
      finished_plug .hole fin⟩
  | @node _ _ _ s ok _ ih =>
    obtain ⟨z,path,fin⟩ := ih
    exact ⟨_,(path.lift (.node s.cat) Step.node).lift (.site s) Step.site,.site ok (.node fin)⟩
  | @nodeAdj s i _ _ _ _ can _ _ ih jh =>
    obtain ⟨u,body,fu⟩ := ih
    obtain ⟨v,inside,fv⟩ := jh
    let host : Live C I T := .node s.cat u
    have prep := (body.lift (.node s.cat) Step.node).lift (.site s) Step.site
    exact ⟨plug host v,prep.chain (.next (.adjoin can) (inside.lift (plug host) (step_under_plug host))),
      finished_plug (.node fu) fv⟩

end TreeAdjoiningWordProblem.ElementaryTAGSteps
