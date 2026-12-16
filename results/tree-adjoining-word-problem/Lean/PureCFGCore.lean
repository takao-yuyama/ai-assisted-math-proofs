import ElementaryTAGSteps
import HeadFiniteFibers
namespace TreeAdjoiningWordProblem.PureCFGCore
open TreeAdjoiningLanguages.ElementaryTAG TreeAdjoiningWordProblem.ElementaryTAGSteps
open TreeAdjoiningLanguages.HeadFiniteFibers
variable {C I T : Type}

abbrev Code (C : Type) := Frame C × List (Frame C)
def frames (q : Code C) := q.1 :: q.2
def site (c : C) : Site C I := ⟨c,fun _ => True,false⟩
def terminal (α : List T) (a : Nat) := if a=0 then none else α[a-1]?

def full (α : List T) : Tree C → Forest C I T none
  | .leaf n a _ => .node (site n) (.leaf (terminal α a))
  | .fork n l r => .node (site n) (.before (full α l) (full α r))

def kids (α : List T) : Tree C → Forest C I T none
  | .leaf _ a _ => .leaf (terminal α a)
  | .fork _ l r => .before (full α l) (full α r)

theorem full_eq (α : List T) (t : Tree C) : (full α t : Forest C I T _) = .node (site (tag t)) (kids α t) := by
  cases t <;> rfl

def branch (α : List T) (fr : Frame C) (k : Forest C I T (some c)) : Forest C I T (some c) :=
  match fr with
  | .left _ r => .after k (full α r)
  | .right _ l => .before (full α l) k

def context (α : List T) (foot : C) : List (Frame C) → Forest C I T (some foot)
  | [] => .foot (site foot)
  | f :: fs => .node (site f.label) (branch α f (context α foot fs))

def auxTree (α : List T) (q : Code C) : Auxiliary C I T :=
  ⟨site q.1.label,branch α q.1 (context α q.1.label q.2)⟩

def initTree (α : List T) (t : Tree C) : Initial C I T := ⟨site (tag t),kids α t⟩

def grammar (α : List T) (s : C) (init : List (Tree C)) (aux : List (Code C)) :
    Grammar C (Fin aux.length) T :=
  ⟨s,init.map (initTree α),fun i => auxTree α (aux.get i)⟩

def live (α : List T) (t : Tree C) : Live C I T := encode (full α t)

private theorem plug_full (α : List T) (t : Tree C) (host : Live C I T) :
    plug host (live α t) = live α t := by
  induction t with
  | leaf => rfl
  | fork n l r ih jh => simp only [live,full,encode,plug] at *; rw [ih,jh]

theorem context_plug (α : List T) (t : Tree C) (fs : List (Frame C)) :
    plug (.node (tag t) (encode (kids α t))) (encode (context α (tag t) fs)) =
      (live α (fill fs t) : Live C I T) := by
  induction fs with
  | nil => simp only [context,encode,plug,fill,live,full_eq]; rfl
  | cons f fs ih =>
    cases f <;> simp only [context,branch,encode,plug,fill,Frame.put,Frame.label,live,full] at * <;>
      rw [ih] <;> rw [show plug (.node (tag t) (encode (kids α t))) (encode (full α _)) = _ from plug_full _ _ _] <;> rfl

theorem lift_step (α : List T) {g : Grammar C I T} (p : List (Frame C)) {t u : Tree C}
    (step : Step g (live α t) (live α u)) : Step g (live α (fill p t)) (live α (fill p u)) := by
  induction p with
  | nil => exact step
  | cons f p ih => cases f with
    | left n v => exact .site (.node (.left ih))
    | right n v => exact .site (.node (.right ih))

private theorem plug_aux (α : List T) (q : Code C) (t : Tree C) (same : q.1.label = tag t) :
    plug (.node (tag t) (encode (kids α t))) (encode (.node (auxTree α q).root (auxTree α q).children)) =
      (live α (fill (frames q) t) : Live C I T) := by
  have general (c : C) (hc : c = tag t) :
      plug (.node (tag t) (encode (kids α t)))
        (encode (.node (site q.1.label) (branch α q.1 (context α c q.2)))) =
        (live α (fill (frames q) t) : Live C I T) := by
    subst c
    simpa only [frames,context,same] using (context_plug (I := I) α t (frames q))
  exact general _ same

theorem adjoin_at (α : List T) (s : C) (init : List (Tree C)) (aux : List (Code C))
    (q : Code C) (hq : q ∈ aux) (t : Tree C) (same : q.1.label = tag t) :
    Step (grammar α s init aux) (live α t) (live α (fill (frames q) t)) := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hq
  have can : (grammar α s init aux).admits (site (tag t)) i :=
    ⟨trivial,(congrArg (fun a : Code C => a.1.label) hi).trans same⟩
  have step := Step.adjoin (host := .node (tag t) (encode (kids α t))) can
  change Step _ _ (plug _ (encode (.node (auxTree α (aux.get i)).root (auxTree α (aux.get i)).children))) at step
  rw [hi,plug_aux α q t same] at step
  unfold live
  rw [full_eq]
  exact step

def Good (h : Rules C) (c : Code C) : Prop :=
  ∀ t, tag t = c.1.label → Valid h t → Valid h (fill (frames c) t)

theorem live_step {α : List T} {s : C} {init : List (Tree C)} {book : List (Code C)} {h : Rules C}
    (good : ∀ q ∈ book, Good h q) (t : Tree C) (valid : Valid h t) {z}
    (st : Step (grammar α s init book) (live α t) z) :
    ∃ u, Valid h u ∧ tag u=tag t ∧ z=live α u := by
  have atRoot (p : Tree C) (vp : Valid h p) (i : Fin book.length)
      (can : (grammar α s init book).admits (site (tag p)) i) :
      ∃ u, Valid h u ∧ tag u = tag p ∧
       plug (.node (tag p) (encode (kids α p))) (encode (TreeAdjoiningWordProblem.ElementaryTAGSteps.aux (grammar α s init book) i)) = live α u := by
    let q := book.get i
    have same : q.1.label = tag p := can.2
    exact ⟨fill (frames q) p,good q (book.get_mem i) p same.symm vp,
      (tag_put q.1 _).trans same,plug_aux α q p same⟩
  induction t generalizing z with
  | leaf n a b =>
    cases st with
    | adjoin can => exact atRoot _ valid _ can
    | site sub => cases sub with | node edge => cases edge
  | fork n l r il ir =>
    cases st with
    | adjoin can => exact atRoot _ valid _ can
    | site sub =>
      cases sub with
      | node wr =>
        cases wr with
        | left edge =>
          obtain ⟨l',vl,e,rfl⟩ := il valid.2.1 edge
          exact ⟨.fork n l' r,⟨by rw [e]; exact valid.1,vl,valid.2.2⟩,rfl,rfl⟩
        | right edge =>
          obtain ⟨r',vr,e,rfl⟩ := ir valid.2.2 edge
          exact ⟨.fork n l r',⟨by rw [e]; exact valid.1,valid.2.1,vr⟩,rfl,rfl⟩

end TreeAdjoiningWordProblem.PureCFGCore
