import WellNestedWordProblem.MalnormalSpecialQuotients.MinimizedCollarPaths

/-! Along a shortest chain in the wall incidence graph, each
turn joins distinct banks and consecutive turns use different
collars. The latter follows from uniqueness of the turn
attached to a bank in a specified collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open Relation
noncomputable section

variable {W T I : Type}
variable (A : W → T → Prop)

structure TurnItinerary (A : W → T → Prop) (first last : W) (n : ℕ) where
  bank : ℕ→W
  turn : ∀ i < n,T
  start : bank 0 = first
  finish : bank n = last
  attaches : ∀ i (hi : i < n),A (bank i) (turn i hi) ∧ A (bank (i+1)) (turn i hi)

private def itineraryOfSteps {first last : W} {n : ℕ} (bank : ℕ→W)
    (start : bank 0 = first) (finish : bank n = last)
    (along : ∀ i < n,∃ t,A (bank i) t ∧ A (bank (i+1)) t) :
    TurnItinerary A first last n where
  bank := bank
  turn i hi := (along i hi).choose
  start := start
  finish := finish
  attaches i hi := (along i hi).choose_spec

theorem turn_itinerary_of_incidence_chain {first last : W}
    (connected : ReflTransGen (fun a b : W=>∃ t,A a t∧A b t) first last) :
    ∃ n,Nonempty (TurnItinerary A first last n) := by
  classical
  induction connected with
  | refl =>
    exact ⟨0,⟨itineraryOfSteps A (fun _=>first) rfl rfl (fun i hi=>(Nat.not_lt_zero _ hi).elim)⟩⟩
  | @tail middle last _ next ih =>
    obtain ⟨n,⟨path⟩⟩ := ih
    let bank (i : ℕ) := if i ≤ n then path.bank i else last
    refine ⟨n+1,⟨itineraryOfSteps A bank (by simp [bank,path.start]) (by simp [bank]) ?_⟩⟩
    intro i hi
    by_cases inner : i < n
    · obtain ⟨p,q⟩ := path.attaches i inner
      exact ⟨path.turn i inner,by simpa [bank,inner.le] using p,
        by simpa [bank,show i+1 ≤ n by omega] using q⟩
    · obtain rfl : i = n := by omega
      simpa [bank,path.finish] using next

private theorem shorten_equal_banks {first last : W} {n : ℕ} (path : TurnItinerary A first last n)
    {i : ℕ} (hi : i < n) (same : path.bank i = path.bank (i+1)) :
    Nonempty (TurnItinerary A first last (n-1)) := by
  let b (j : ℕ) := if j ≤ i then path.bank j else path.bank (j+1)
  have firstAt : b 0 = first := by simp [b,path.start]
  have lastAt : b (n-1) = last := by
    by_cases atEnd : n-1 ≤ i
    · have eq : n-1 = i := by omega
      rw [eq]
      simpa [b,same,show i+1 = n by omega] using path.finish
    · simpa [b,atEnd,show n-1+1 = n by omega] using path.finish
  refine ⟨itineraryOfSteps A b firstAt lastAt ?_⟩
  intro j hj
  by_cases left : j < i
  · obtain ⟨p,q⟩ := path.attaches j (by omega)
    exact ⟨_,by simpa [b,left.le] using p,by simpa [b,show j+1 ≤ i by omega] using q⟩
  · have valid : j+1 < n := by omega
    obtain ⟨p,q⟩ := path.attaches (j+1) valid
    have before : b j = path.bank (j+1) := by
      by_cases eq : j = i
      · subst j
        simp [b,same]
      · simp [b,show ¬j ≤ i by omega]
    have after : b (j+1) = path.bank (j+1+1) := by simp [b,show ¬j+1 ≤ i by omega]
    exact ⟨_,before ▸ p,after ▸ q⟩

private theorem shorten_through_same_turn {first last : W} {n : ℕ} (path : TurnItinerary A first last n)
    {i : ℕ} (hi : i+1 < n) (same : path.turn i (by omega) = path.turn (i+1) hi) :
    Nonempty (TurnItinerary A first last (n-1)) := by
  let b (j : ℕ) := if j ≤ i then path.bank j else path.bank (j+1)
  have firstAt : b 0 = first := by simp [b,path.start]
  have lastAt : b (n-1) = last := by
    simpa [b,show ¬n-1 ≤ i by omega,show n-1+1 = n by omega] using path.finish
  refine ⟨itineraryOfSteps A b firstAt lastAt ?_⟩
  intro j hj
  by_cases earlier : j < i
  · obtain ⟨p,q⟩ := path.attaches j (by omega)
    exact ⟨_,by simpa [b,earlier.le] using p,by simpa [b,show j+1 ≤ i by omega] using q⟩
  by_cases equal : j = i
  · subst j
    refine ⟨path.turn i (by omega),?_,?_⟩
    · simpa [b] using (path.attaches i (by omega)).1
    · simpa [b,same,show ¬i+1 ≤ i by omega] using (path.attaches (i+1) hi).2
  · obtain ⟨p,q⟩ := path.attaches (j+1) (by omega)
    exact ⟨_,by simpa [b,show ¬j ≤ i by omega] using p,
      by simpa [b,show ¬j+1 ≤ i by omega] using q⟩

theorem shortest_turn_itinerary
    (collar : T → I)
    (unique : ∀ w t s,A w t → A w s → collar t = collar s → t = s)
    {first last : W} (connected : ∃ n,Nonempty (TurnItinerary A first last n)) :
    ∃ n,∃ path : TurnItinerary A first last n,
      (∀ i < n,path.bank i ≠ path.bank (i+1)) ∧
      (∀ i (hi : i+1 < n),collar (path.turn i (by omega)) ≠ collar (path.turn (i+1) hi)) := by
  classical
  obtain ⟨path⟩ := Nat.find_spec connected
  refine ⟨Nat.find connected,path,?_,?_⟩
  · intro i hi equal
    have bound := Nat.find_min' connected (shorten_equal_banks A path hi equal)
    omega
  · intro i hi equal
    have same := unique (path.bank (i+1)) _ _ (path.attaches i (by omega)).2
      (path.attaches (i+1) hi).1 equal
    have bound := Nat.find_min' connected (shorten_through_same_turn A path hi same)
    omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.shortest_turn_itinerary
