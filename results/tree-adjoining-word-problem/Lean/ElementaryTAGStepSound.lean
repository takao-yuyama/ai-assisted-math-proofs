import ElementaryTAGStepCore

/-! Soundness of sequential adjunction, including interleavings above and below
the foot. A live site can evaluate its body and wrap the resulting tree in
a fully derived auxiliary. Evaluation of a plugged elementary auxiliary
recovers one host evaluation because its elementary forest has a unique foot. -/

namespace TreeAdjoiningWordProblem.ElementaryTAGSteps
open TreeAdjoiningLanguages.ElementaryTAG
variable {C I T : Type} {g : Grammar C I T}

private inductive Evaluates (g : Grammar C I T) : Live C I T → Raw C T → Prop where
  | leaf : Evaluates g (.leaf a) (.leaf a)
  | hole : Evaluates g (.hole c) (.hole c)
  | beside (left : Evaluates g x a) (right : Evaluates g y b) :
      Evaluates g (.beside x y) (.beside a b)
  | node (body : Evaluates g x a) : Evaluates g (.node c x) (.node c a)
  | skip (ok : s.obligatory = false) (body : Evaluates g x a) :
      Evaluates g (.site s x) a
  | adjoin (can : g.admits s i) (body : Evaluates g x h)
      (auxTree : Derived g (aux g i) a) : Evaluates g (.site s x) (Raw.graft h a)

private theorem finish_eval (d : Finished x r) : Evaluates g x r := by
  induction d with
  | leaf => exact .leaf
  | hole => exact .hole
  | beside _ _ ih jh => exact .beside ih jh
  | node _ ih => exact .node ih
  | site ok _ ih => exact .skip ok ih

private theorem decode {f} (e : Forest C I T f) {r} (d : Evaluates g (encode e) r) :
    Derived g e r := by
  induction e generalizing r with
  | leaf => cases d; exact .leaf
  | foot s =>
    cases d with
    | skip ok body => cases body; exact .foot ok
    | adjoin can body a => cases body; exact .footAdj can a
  | before _ _ ih jh => cases d with | beside dl dr => exact .before (ih dl) (jh dr)
  | after _ _ ih jh => cases d with | beside dl dr => exact .after (ih dl) (jh dr)
  | node s children ih =>
    cases d with
    | skip ok body => cases body with | node b => exact .node ok (ih b)
    | adjoin can body a => cases body with | node b => exact .nodeAdj can (ih b) a

private theorem plug_closed {f} (e : Forest C I T f) (host : Live C I T) :
    f = none → plug host (encode e) = encode e := by
  induction e with
  | leaf => intro _; rfl
  | foot | after => intro h; cases h
  | before l r ih jh => intro h; simp only [encode,plug,ih rfl,jh h]
  | node s children ih => intro h; simp only [encode,plug,ih h]

private theorem unpack {f} (e : Forest C I T f) (host : Live C I T) {r}
    (openFoot : f ≠ none) (d : Evaluates g (plug host (encode e)) r) :
    ∃ h a, Evaluates g host h ∧ Derived g e a ∧ r = Raw.graft h a := by
  induction e generalizing r with
  | leaf => exact False.elim (openFoot rfl)
  | foot s =>
    cases d with
    | skip ok body => exact ⟨_, .hole s.cat, body, .foot ok, rfl⟩
    | adjoin can body a =>
      exact ⟨_, _, body, .footAdj can a, by rw [graft_assoc]; rfl⟩
  | before l right _ ih =>
    cases d with
    | beside dl dr =>
      rw [plug_closed l host rfl] at dl
      have left := decode l dl
      obtain ⟨h,a,he,ae,eq⟩ := ih openFoot dr
      exact ⟨h,_,he,.before left ae, by simp only [Raw.graft,closed_graft left h,eq]⟩
  | after left right ih _ =>
    cases d with
    | beside dl dr =>
      rw [plug_closed right host rfl] at dr
      have re := decode right dr
      obtain ⟨h,a,he,ae,eq⟩ := ih (by simp) dl
      exact ⟨h,_,he,.after ae re, by simp only [Raw.graft,closed_graft re h,eq]⟩
  | node s children ih =>
    cases d with
    | skip ok body =>
      cases body with
      | node b =>
        obtain ⟨h,a,he,ae,eq⟩ := ih openFoot b
        exact ⟨h,_,he,.node ok ae,by simp only [Raw.graft,eq]⟩
    | adjoin can body a =>
      cases body with
      | node b =>
        obtain ⟨h,t,he,te,eq⟩ := ih openFoot b
        exact ⟨h,_,he,.nodeAdj can te a,by rw [graft_assoc]; simp only [Raw.graft,eq]⟩

private theorem backward (st : Step g x y) {r} (d : Evaluates g y r) :
    Evaluates g x r := by
  induction st generalizing r with
  | @adjoin s i host can =>
    obtain ⟨h,a,he,ae,rfl⟩ := unpack (aux g i) host (by simp) d
    exact .adjoin can he ae
  | left _ ih => cases d with | beside dl dr => exact .beside (ih dl) dr
  | right _ ih => cases d with | beside dl dr => exact .beside dl (ih dr)
  | node _ ih => cases d with | node de => exact .node (ih de)
  | site _ ih =>
    cases d with
    | skip ok de => exact .skip ok (ih de)
    | adjoin can de a => exact .adjoin can (ih de) a

private theorem backward_many (steps : Steps g x y) (d : Evaluates g y r) :
    Evaluates g x r := by
  induction steps with
  | refl => exact d
  | next head _ ih => exact backward head (ih d)

/-- A completed elementary forest produced by sequential adjunction has an
inductive derivation of exactly the same labeled output tree. -/
theorem sound {f} {e : Forest C I T f} (steps : Steps g (encode e) endTree)
    (finish : Finished endTree r) : Derived g e r :=
  decode e (backward_many steps (finish_eval finish))

end TreeAdjoiningWordProblem.ElementaryTAGSteps

