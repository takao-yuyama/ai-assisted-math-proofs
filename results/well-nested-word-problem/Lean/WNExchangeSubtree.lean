import WNExchangePackedTree

/-! Every rendered row of a child expansion belongs to that child's subtree.
If all changing row cells in the subtree are selected on the same side, its
entire physical interchange has the uniform donor spelling and contracts. -/
namespace WellNestedWordProblem.Exchange.Subtree
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.PackedTree WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.Minority
open WellNestedWordProblem.Exchange.FourWord (Compatible compatible_choice)
open WellNestedWordProblem.Exchange.Positions (overlay)
open WellNestedWordProblem.Exchange.Word (overlay_append overlay_fixed)
variable {d : Nat} {I T G : Type} [Group G]

def allows (P : I→Prop) : Slot d I → Prop
  | .row i => P i
  | _ => True

def Safe (P : I→Prop) (w : Word (Slot d I)) := ∀ p∈w, allows P p.1

private theorem inv_safe (P : I→Prop) (u : Word (Slot d I)) : Safe P (inverse u) ↔ Safe P u := by
  constructor
  · intro h p hp
    exact h (p.1,!p.2) (List.mem_map.mpr ⟨p,List.mem_reverse.mpr hp,rfl⟩)
  · intro h p hp
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hp
    exact h v (List.mem_reverse.mp mem)
private theorem sign_safe (P : I→Prop) (b : Bool) (u : Word (Slot d I)) : Safe P (sign b u) ↔ Safe P u := by
  cases b <;> simp [sign,inv_safe]
private theorem app_safe (P : I→Prop) (u v : Word (Slot d I)) : Safe P (u++v) ↔ Safe P u ∧ Safe P v := by
  exact ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha),fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h a ha => (List.mem_append.mp ha).elim (h.1 a) (h.2 a)⟩
private theorem flat_safe {A : Type} (P : I→Prop) (xs : List A) (f : A→Word (Slot d I)) :
    Safe P (xs.flatMap f) ↔ ∀ a∈xs, Safe P (f a)  := by
  constructor
  · exact fun h a ha p hp => h p (List.mem_flatMap.mpr ⟨a,ha,hp⟩)
  · intro h p hp; obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp; exact h a ha p hp
private theorem atom_safe (P : I→Prop) (a : Slot d I) : Safe P (atom a) ↔ allows P a := by simp [Safe,atom]
private theorem descend_safe (P : I→Prop) (j : Fin d) (u : Word (Slot d I)) :
    Safe P (rename (descend j) u) ↔ Safe P u := by
  have inv (a : Slot d I) : allows P (descend j a) ↔ allows P a := by cases a <;> rfl
  constructor
  · intro h p hp
    exact (inv _).mp (h (descend j p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · intro h p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact (inv _).mpr (h q hq)

omit [Group G] in
theorem support (t : Tree d I) (s : List (Fin d)→Fin d→Bool) (P : I → Prop)
    (member : ∀ i, Within (.leaf i) t → P i) : Safe P (emit s t) := by
  induction t generalizing s with
  | leaf i => exact (atom_safe P _).mpr (member i (.root _))
  | node f ih =>
    simp only [emit,inv_safe,app_safe,atom_safe,allows,flat_safe,sign_safe,descend_safe,true_and,and_true]
    exact fun j _ => ih j _ (fun i h => member i (.child j h))

private theorem whole {A : Type} (ls : List A) (M : A→List Bool) (left right : A→List T) (b : Bool)
    (len : ∀ a∈ls, (M a).length=(left a).length ∧ (M a).length=(right a).length)
    (agree : ∀ a∈ls, overlay (M a) (left a) (right a) = if b then right a else left a) :
    overlay (ls.flatMap M) (ls.flatMap left) (ls.flatMap right) = if b then ls.flatMap right else ls.flatMap left := by
  induction ls with
  | nil => cases b <;> rfl
  | cons j js ih =>
    simp only [List.flatMap_cons]
    rw [overlay_append _ _ _ _ _ _ (len j (by simp)).1 (len j (by simp)).2,agree j (by simp),
      ih (fun a ha => len a (by simp [ha])) (fun a ha => agree a (by simp [ha]))]
    cases b <;> rfl

abbrev Test (d : Nat) (I : Type) := Slot d I × Bool

private theorem uniform (t : Tree d I) (o : List (Fin d)→Op d G) (k : G)
    (fix : ∀ p, (o p).apply (fun _ => k)=k) : evaluate o (fun _ => k) t=k := by
  induction t generalizing o with
  | leaf => rfl
  | node f ih =>
    change (o []).apply _ = k
    have eq (j : Fin d) := ih j (fun p => o (j::p)) (fun p => fix (j::p))
    exact (congrArg (Op.apply (o [])) (funext eq)).trans (fix [])

/-- `fixed` says that the two row donors already agree on every literal
which spells a coefficient or an auxiliary variable. `selected` need only
control the rows inside the designated subtree. -/
theorem contract (e : T → G) (o : List (Fin d) → Op d G) (t : Tree d I) (b : Bool) (h₀ h₁ : G)
    (M : Test d I → List Bool) (left right : Test d I → List T)
    (ll : ∀ a, (M a).length=(left a).length) (lr : ∀ a, (M a).length=(right a).length)
    (fixed : ∀ p, (∀ i, p.1 ≠ Slot.row i) → left p = right p)
    (selected : ∀ i, Within (.leaf i) t → ∀ s, Compatible (M (.row i,s)) (left (.row i,s)) (right (.row i,s)) b)
    (old : ∀ p, WellNestedWordProblem.Exchange.Word.value e (left p) = WellNestedWordProblem.Exchange.Mixed.signed p.2 (supply o (fun _ => h₀) p.1))
    (new : ∀ p, WellNestedWordProblem.Exchange.Word.value e (right p) = WellNestedWordProblem.Exchange.Mixed.signed p.2 (supply o (fun _ => h₁) p.1))
    (diagonal : ∀ p, (o p).apply (fun _ => if b then h₁ else h₀) = if b then h₁ else h₀) :
    let U := emit (fun p => (o p).sign) t
    WellNestedWordProblem.Exchange.Word.value e (overlay (U.flatMap M) (U.flatMap left) (U.flatMap right)) = if b then h₁ else h₀ := by
  intro U
  have safe := support t (fun p => (o p).sign) (fun i => Within (.leaf i) t) (fun _ h => h)
  have untouched (p : Test d I) (constant : ∀ i, p.1 ≠ Slot.row i) :
      overlay (M p) (left p) (right p) = if b then right p else left p := by
    rw [fixed p constant,overlay_fixed _ _ (lr _)]
    cases b <;> rfl
  have each (p : Test d I) (hp : p∈U) : overlay (M p) (left p) (right p) = if b then right p else left p := by
    obtain ⟨tag,s⟩ := p
    cases tag with
    | row i => exact compatible_choice _ _ _ _ (ll _) (lr _) (selected i (safe _ hp) s)
    | left adr | right adr | coefficient adr j =>
      exact untouched _ (fun _ h => by cases h)
  rw [whole U M left right b (fun p _ => ⟨ll p,lr p⟩) each]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at diagonal ⊢
  · exact (evaluated e o _ t left old).trans (uniform t o h₀ diagonal)
  · exact (evaluated e o _ t right new).trans (uniform t o h₁ diagonal)

#print axioms contract
end WellNestedWordProblem.Exchange.Subtree
