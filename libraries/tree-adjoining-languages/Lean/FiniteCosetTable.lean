import HeadSimulation

/-! Restrict the ambient right cosets to a finite graph. After flattening,
each side of a binary head rule contains at most two pieces. The midpoint is
either the end of a coordinate child, or the result of multiplying its
parent's start by a single atom. -/

namespace TreeAdjoiningLanguages.FiniteCosetTable

open MullerSchupp.HeadSimulation

variable {T G S N : Type}

def modePoints : Mode S → List S
  | .finiteValues | .finiteGaps => []
  | .coordinates p q r s => [p,q,r,s]

def inList (xs : List S) : Slot S → Prop
  | .unused | .atom => True
  | .path p q => p ∈ xs ∧ q ∈ xs

private theorem modePoints_fit (m : Mode S) :
    inList (modePoints m) m.first ∧ inList (modePoints m) m.second := by
  cases m <;> simp [modePoints, Mode.first, Mode.second, inList]

private theorem widen {xs ys : List S} {slot : Slot S} (sub : xs ⊆ ys) (inside : inList xs slot) :
    inList ys slot := by
  cases slot with
  | atom | unused => trivial
  | path p q => exact ⟨sub inside.1, sub inside.2⟩

def endpoints (names : List N) (mode : N → Mode S) : List S :=
  names.flatMap fun n => modePoints (mode n)

theorem ports_in_endpoints (names : List N) (allNames : ∀ n, n ∈ names) (mode : N → Mode S) (n : N) :
    inList (endpoints names mode) (mode n).first ∧ inList (endpoints names mode) (mode n).second := by
  have inside : modePoints (mode n) ⊆ endpoints names mode :=
    fun _ hx => List.mem_flatMap.mpr ⟨n, allNames n, hx⟩
  exact ⟨widen inside (modePoints_fit _).1, widen inside (modePoints_fit _).2⟩

def states (ports : List S) (atoms : List G) (step : S → G → S) :=
  ports ++ ports.flatMap fun p => atoms.map (step p)

private theorem port_mem (ports : List S) (atoms : List G) (step : S → G → S) :
    ports ⊆ states ports atoms step := fun _ h => List.mem_append_left _ h

private theorem step_mem {ports : List S} {atoms : List G} (step : S → G → S)
    {p : S} {a : G} (hp : p ∈ ports) (ha : a ∈ atoms) :
    step p a ∈ states ports atoms step := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨p, hp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)

noncomputable def index (xs : List S) (s : S) : Fin (xs.length + 1) := by
  classical
  exact ⟨xs.idxOf s, Nat.lt_succ_of_le List.idxOf_le_length⟩

theorem index_injective_on {xs : List S} {x y : S} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : index xs x = index xs y) : x = y := by
  classical
  have same : xs.idxOf x = xs.idxOf y := congrArg Fin.val eq
  have left := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have right := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  rw [← left, ← right]
  congr 1

def mapSlot {S' : Type} (f : S → S') : Slot S → Slot S'
  | .unused => .unused
  | .atom => .atom
  | .path p q => .path (f p) (f q)

@[local simp] theorem map_atom {S' : Type} (f : S → S') : mapSlot f .atom = .atom := rfl

def mapMode {S' : Type} (f : S → S') : Mode S → Mode S'
  | .finiteValues => .finiteValues
  | .finiteGaps => .finiteGaps
  | .coordinates p q r s => .coordinates (f p) (f q) (f r) (f s)

@[local simp] theorem map_first {S' : Type} (f : S → S') (m : Mode S) :
    (mapMode f m).first = mapSlot f m.first := by cases m <;> rfl
@[local simp] theorem map_second {S' : Type} (f : S → S') (m : Mode S) :
    (mapMode f m).second = mapSlot f m.second := by cases m <;> rfl

def ambient (atoms : List G) (step : S → G → S) : Table G S where
  atoms := atoms
  edge p a q := a ∈ atoms ∧ step p a = q

noncomputable def restricted (xs : List S) (atoms : List G) (step : S → G → S) :
    Table G (Fin (xs.length + 1)) where
  atoms := atoms
  edge i a j := ∃ p ∈ xs, ∃ q ∈ xs, index xs p = i ∧ index xs q = j ∧ a ∈ atoms ∧ step p a = q

theorem restricted_edge_iff {xs : List S} {atoms : List G} {step : S → G → S}
    {p q : S} {a : G} (hp : p ∈ xs) (hq : q ∈ xs) :
    (restricted xs atoms step).edge (index xs p) a (index xs q) ↔ a ∈ atoms ∧ step p a = q := by
  constructor
  · rintro ⟨p', hp', q', hq', ip, iq, ha, edge⟩
    obtain rfl := index_injective_on hp' hp ip
    obtain rfl := index_injective_on hq' hq iq
    exact ⟨ha, edge⟩
  · intro edge
    exact ⟨p,hp,q,hq,rfl,rfl,edge⟩

private theorem restrict_one {xs : List S} {atoms : List G} {step : S → G → S}
    {x target : Slot S} {a : G} (bounds : inList xs target) (fit : Fits (ambient atoms step) x target a) :
    Fits (restricted xs atoms step) (mapSlot (index xs) x) (mapSlot (index xs) target) a := by
  cases target with
  | unused => cases x <;> trivial
  | atom => cases x <;> exact fit
  | path p q =>
    cases x with
    | unused => exact fit
    | atom => exact (restricted_edge_iff bounds.1 bounds.2).mpr fit
    | path i j =>
      obtain ⟨rfl, rfl⟩ := fit
      exact ⟨rfl,rfl⟩

private theorem midpoint_mem {ports : List S} {atoms : List G} {step : S → G → S}
    {source : Slot S} {a : G} {p q : S} (start : p ∈ ports) (inside : inList ports source)
    (fit : Fits (ambient atoms step) source (.path p q) a) : q ∈ states ports atoms step := by
  cases source with
  | unused => exact False.elim fit
  | atom => exact fit.2 ▸ step_mem step start fit.1
  | path i j => exact fit.2 ▸ port_mem ports atoms step inside.2

private theorem restrict_two {e : Evaluation T G} {ports : List S} {atoms : List G} {step : S → G → S}
    {x y target : Slot S} {a b : G} (first : inList ports x) (dest : inList ports target)
    (fit : FitsTwo e (ambient atoms step) x y target a b) :
    let xs := states ports atoms step
    FitsTwo e (restricted xs atoms step) (mapSlot (index xs) x) (mapSlot (index xs) y)
      (mapSlot (index xs) target) a b := by
  dsimp only
  cases target with
  | unused => trivial
  | atom =>
    obtain ⟨rfl, rfl, known⟩ := fit
    exact ⟨rfl,rfl,known⟩
  | path p r =>
    obtain ⟨q, left, right⟩ := fit
    have mid := midpoint_mem dest.1 first left
    have hp := port_mem ports atoms step dest.1
    have hr := port_mem ports atoms step dest.2
    exact ⟨_, restrict_one (show inList _ (.path p q) from ⟨hp,mid⟩) left,
      restrict_one (show inList _ (.path q r) from ⟨mid,hr⟩) right⟩

noncomputable def reindexPlan (xs : List S) (plan : Plan N G S) : Plan N G (Fin (xs.length + 1)) where
  mode n := mapMode (index xs) (plan.mode n)
  gaps := plan.gaps
  result := plan.result

private theorem was_gap {S' : Type} {f : S → S'} {m : Mode S}
    (gap : mapMode f m = .finiteGaps) : m = .finiteGaps := by cases m <;> simp_all [mapMode]

/-- The certificates on all cosets restrict to certificates on the explicit
finite graph F ∪ F·D. The spare index has no incident edges. -/
theorem restrict_certificates {e : Evaluation T G} {h : HeadRules N T}
    (atoms : List G) (step : S → G → S) (plan : Plan N G S)
    (names : List N) (allNames : ∀ n, n ∈ names)
    (data : Certificates e h (ambient atoms step) plan) :
    let xs := states (endpoints names plan.mode) atoms step
    Certificates e h (restricted xs atoms step) (reindexPlan xs plan) := by
  let F := endpoints names plan.mode
  let xs := states F atoms step
  have port := ports_in_endpoints names allNames plan.mode
  have all := port_mem F atoms step
  refine { knownResult := data.knownResult, valueResult := data.valueResult,
           bridge := ?_, terminal := ?_, left := ?_, right := ?_, wrap := ?_ }
  · intro A p q r s t modeEq req
    change mapMode (index xs) (plan.mode A) = _ at modeEq
    cases original : plan.mode A with
    | finiteValues | finiteGaps => simp [original, mapMode] at modeEq
    | coordinates i j k l =>
      rw [original] at modeEq
      cases modeEq
      have bounds := port A
      rw [original] at bounds
      exact (restricted_edge_iff (all bounds.1.2) (all bounds.2.1)).mpr (data.bridge original req)
  · intro A a b rule
    obtain ⟨l,r⟩ := data.terminal rule
    simpa [reindexPlan] using And.intro
      (restrict_one (widen all (port A).1) l) (restrict_one (widen all (port A).2) r)
  · intro A B C u v x y rule b c
    obtain ⟨req, l, r, next⟩ := data.left rule b c
    refine ⟨req, ?_, ?_, fun eq => next (was_gap eq)⟩
    · simpa [reindexPlan] using restrict_two (ports := F) (show inList F (.atom : Slot S) from trivial) (port A).1 l
    · simpa [reindexPlan] using restrict_one (widen all (port A).2) r
  · intro A B C u v x y rule b c
    obtain ⟨req, l, r, next⟩ := data.right rule b c
    refine ⟨req, ?_, ?_, fun eq => next (was_gap eq)⟩
    · simpa [reindexPlan] using restrict_one (widen all (port A).1) l
    · simpa [reindexPlan] using restrict_two (ports := F) (port B).2 (port A).2 r
  · intro A B C u v x y rule b c
    obtain ⟨l, r, next⟩ := data.wrap rule b c
    refine ⟨?_, ?_, fun eq => next (was_gap eq)⟩
    · simpa [reindexPlan] using restrict_two (ports := F) (port B).1 (port A).1 l
    · simpa [reindexPlan] using restrict_two (ports := F) (port C).2 (port A).2 r

end TreeAdjoiningLanguages.FiniteCosetTable
