import FiniteCosetTable
import HeadResources

/-! Construct every rule of the ambient certificate from values, the action
of the group, and the entrance calculation for a child spanning its parent.
The finite restriction and gap table are actual constructions. -/

namespace TreeAdjoiningLanguages.HeadRuleLayout

open MullerSchupp.HeadSimulation
open TreeAdjoiningLanguages.FiniteCosetTable (ambient)

variable {T N S G : Type}

structure RightAction (e : Evaluation T G) (S : Type) where
  step : S → G → S
  one (p : S) : step p e.one = p
  mul (p : S) (a b : G) : step p (e.mul a b) = step (step p a) b

/-- Actual fixed surrounding words of a child spanning both components;
the sibling can be any realization. The four words are L,R,L',R'. -/
inductive Spans (h : HeadRules N T) : N → N → Word T → Word T → Word T → Word T → Prop where
  | left (rule : h.left A B C) (fixed : Head h B u v) : Spans h A C (u ++ v) [] [] []
  | right (rule : h.right A B C) (fixed : Head h C x y) : Spans h A B [] [] [] (x ++ y)
  | wrapOuter (rule : h.wrap A B C) (fixed : Head h C x y) : Spans h A B [] x y []
  | wrapInner (rule : h.wrap A B C) (fixed : Head h B u v) : Spans h A C u [] [] v

/-- Check a single component's group value with its fixed port data. -/
def ValueAt (atoms : List G) (step : S → G → S) (slot : Slot S) (a : G) : Prop :=
  match slot with
  | .unused => True
  | .atom => a ∈ atoms
  | .path p q => step p a = q

/-- Condition at the entrance to the child, after evaluating the part of
the parent's component preceding it. No condition on an exit is assumed. -/
def Enters (step : S → G → S) (source target : Slot S) (prefixValue : G) : Prop :=
  match target, source with
  | .unused, _ => True
  | .atom, .atom => True
  | .path _ _, .atom => True
  | .path p _, .path s _ => step p prefixValue = s
  | _, _ => False

private theorem atom_enters (step : S → G → S) (target : Slot S) (v : G) : Enters step .atom target v := by
  cases target <;> trivial

private theorem slot_fits {atoms : List G} {step : S → G → S} {slot : Slot S}
    {p s u v : S} {prefixValue a : G} (start : step p prefixValue = u)
    (endAt : step u a = v) (data : ValueAt atoms step slot a)
    (port : Enters step slot (.path p s) prefixValue) :
    Fits (ambient atoms step) slot (.path u v) a := by
  cases slot with
  | unused => exact False.elim port
  | atom => exact ⟨data, endAt⟩
  | path x y =>
    change step p prefixValue = x at port
    change step x a = y at data
    have same : x = u := port.symm.trans start
    exact ⟨same, data.symm.trans (same ▸ endAt)⟩

theorem fit_one {e : Evaluation T G} (act : RightAction e S) {atoms : List G}
    {source target : Slot S} {a : G} (child : ValueAt atoms act.step source a)
    (parent : ValueAt atoms act.step target a) (port : Enters act.step source target e.one) :
    Fits (ambient atoms act.step) source target a := by
  cases target with
  | unused => cases source <;> trivial
  | atom => cases source <;> exact port
  | path p q => exact slot_fits (act.one p) parent child port

theorem fit_two {e : Evaluation T G} (act : RightAction e S) {atoms : List G}
    {x y target : Slot S} {a b : G} (l : ValueAt atoms act.step x a)
    (r : ValueAt atoms act.step y b) (parent : ValueAt atoms act.step target (e.mul a b))
    (entL : Enters act.step x target e.one) (entR : Enters act.step y target a) :
    FitsTwo e (ambient atoms act.step) x y target a b := by
  cases target with
  | unused => trivial
  | atom =>
    have lx : x = .atom := by cases x <;> simp_all [Enters]
    have ry : y = .atom := by cases y <;> simp_all [Enters]
    exact ⟨lx,ry,parent⟩
  | path p q =>
    change act.step p (e.mul a b) = q at parent
    rw [act.mul] at parent
    exact ⟨act.step p a, slot_fits (act.one p) rfl l entL, slot_fits rfl parent r entR⟩

/-- Group- and context-level properties supplied by the preceding lemmas.
There are no statements about the target grammar or choices of intermediate
states. The only spanning-child conditions concern the two entrances. -/
structure Facts (e : Evaluation T G) (h : HeadRules N T) (act : RightAction e S)
    (data : TreeAdjoiningLanguages.HeadResources.Input N G) (mode : N → Mode S) where
  sameOne : data.one = e.one
  terminalValues : ∀ {A a b}, h.terminal A a b →
    e.value a.toList ∈ data.terminals ∧ e.value b.toList ∈ data.terminals
  evaluation : ∀ {A u v t}, Head h A u v → data.middle A t →
    e.mul (e.mul (e.value u) t) (e.value v) = data.result A t
  components : ∀ {A u v}, Head h A u v →
    ValueAt (TreeAdjoiningLanguages.HeadResources.atoms data) act.step (mode A).first (e.value u) ∧
    ValueAt (TreeAdjoiningLanguages.HeadResources.atoms data) act.step (mode A).second (e.value v)
  enterChild : ∀ {A B L R L' R'}, Spans h A B L R L' R' →
    Enters act.step (mode B).first (mode A).first (e.value L) ∧
    Enters act.step (mode B).second (mode A).second (e.value L')
  middleEdge : ∀ {A p q r s t}, mode A = .coordinates p q r s → data.middle A t → act.step q t = r
  small : ∀ {A}, mode A = .finiteGaps → ∀ t, data.middle A t → t ∈ data.smallGaps A
  leftMiddle : ∀ {A B C}, h.left A B C →
    data.middle B e.one ∧ ∀ t, data.middle A t → data.middle C t
  rightMiddle : ∀ {A B C}, h.right A B C →
    data.middle C e.one ∧ ∀ t, data.middle A t → data.middle B t
  wrapMiddle : ∀ {A B C}, h.wrap A B C → ∀ t, data.middle A t →
    data.middle C t ∧ data.middle B (data.result C t)

private theorem flat_known {e : Evaluation T G} {h : HeadRules N T} {act : RightAction e S}
    {data : TreeAdjoiningLanguages.HeadResources.Input N G} {mode : N → Mode S} (facts : Facts e h act data mode)
    {A : N} {u v : Word T} (d : Head h A u v) (real : data.middle A e.one) :
    e.value (u ++ v) ∈ TreeAdjoiningLanguages.HeadResources.atoms data := by
  have req := TreeAdjoiningLanguages.HeadResources.one_requested data (facts.sameOne ▸ real)
  have eq := facts.evaluation d real
  have ins : e.value (u ++ []) = e.mul (e.value u) e.one := by rw [e.append, e.empty]
  simp only [List.append_nil] at ins
  rw [e.append, ins, eq]
  simpa [facts.sameOne] using TreeAdjoiningLanguages.HeadResources.result_known req

theorem ambient_certificates {e : Evaluation T G} {h : HeadRules N T} {act : RightAction e S}
    {data : TreeAdjoiningLanguages.HeadResources.Input N G} {mode : N → Mode S} (facts : Facts e h act data mode) :
    Certificates e h (ambient (TreeAdjoiningLanguages.HeadResources.atoms data) act.step) (TreeAdjoiningLanguages.HeadResources.plan data mode) := by
  refine { knownResult := fun req => TreeAdjoiningLanguages.HeadResources.result_known req,
           valueResult := fun d req => facts.evaluation d ((TreeAdjoiningLanguages.HeadResources.requests_iff ..).mp req).2,
           bridge := ?_, terminal := ?_, left := ?_, right := ?_, wrap := ?_ }
  · intro A p q r s t eq req
    exact ⟨TreeAdjoiningLanguages.HeadResources.request_known req, facts.middleEdge eq ((TreeAdjoiningLanguages.HeadResources.requests_iff ..).mp req).2⟩
  · intro A a b rule
    obtain ⟨l,r⟩ := facts.terminalValues rule
    obtain ⟨pl,pr⟩ := facts.components (.terminal rule)
    exact ⟨fit_one act (TreeAdjoiningLanguages.HeadResources.terminal_known data l) pl (atom_enters ..),
      fit_one act (TreeAdjoiningLanguages.HeadResources.terminal_known data r) pr (atom_enters ..)⟩
  · intro A B C u v x y rule bh ch
    obtain ⟨flat, propagate⟩ := facts.leftMiddle rule
    obtain ⟨c1,c2⟩ := facts.components ch
    obtain ⟨enter1,enter2⟩ := facts.enterChild (.left rule bh)
    obtain ⟨p1,p2⟩ := facts.components (.left rule bh ch)
    rw [e.append] at p1
    rw [e.empty] at enter2
    refine ⟨by simpa only [TreeAdjoiningLanguages.HeadResources.plan, facts.sameOne] using TreeAdjoiningLanguages.HeadResources.one_requested data (facts.sameOne ▸ flat),
      fit_two act (flat_known facts bh flat) c1 p1 (atom_enters ..) enter1,
      fit_one act c2 p2 enter2, ?_⟩
    intro _ t req
    exact TreeAdjoiningLanguages.HeadResources.carry req (propagate t ((TreeAdjoiningLanguages.HeadResources.requests_iff ..).mp req).2)
  · intro A B C u v x y rule bh ch
    obtain ⟨flat, propagate⟩ := facts.rightMiddle rule
    obtain ⟨b1,b2⟩ := facts.components bh
    obtain ⟨enter1,enter2⟩ := facts.enterChild (.right rule ch)
    obtain ⟨p1,p2⟩ := facts.components (.right rule bh ch)
    rw [e.append] at p2
    rw [e.empty] at enter1 enter2
    refine ⟨by simpa only [TreeAdjoiningLanguages.HeadResources.plan, facts.sameOne] using TreeAdjoiningLanguages.HeadResources.one_requested data (facts.sameOne ▸ flat),
      fit_one act b1 p1 enter1, fit_two act b2 (flat_known facts ch flat) p2 enter2 (atom_enters ..), ?_⟩
    intro _ t req
    exact TreeAdjoiningLanguages.HeadResources.carry req (propagate t ((TreeAdjoiningLanguages.HeadResources.requests_iff ..).mp req).2)
  · intro A B C u v x y rule bh ch
    obtain ⟨b1,b2⟩ := facts.components bh
    obtain ⟨c1,c2⟩ := facts.components ch
    obtain ⟨bStart,bEnd⟩ := facts.enterChild (.wrapOuter rule ch)
    obtain ⟨cStart,cEnd⟩ := facts.enterChild (.wrapInner rule bh)
    obtain ⟨p1,p2⟩ := facts.components (.wrap rule bh ch)
    rw [e.append] at p1 p2
    rw [e.empty] at bStart cEnd
    refine ⟨fit_two act b1 c1 p1 bStart cStart, fit_two act c2 b2 p2 cEnd bEnd, ?_⟩
    intro gap t req
    obtain ⟨inner,outer⟩ := facts.wrapMiddle rule t ((TreeAdjoiningLanguages.HeadResources.requests_iff ..).mp req).2
    exact TreeAdjoiningLanguages.HeadResources.wrapping req (facts.small gap) inner outer

theorem finite_certificates {e : Evaluation T G} {h : HeadRules N T} {act : RightAction e S}
    {data : TreeAdjoiningLanguages.HeadResources.Input N G} {mode : N → Mode S} (facts : Facts e h act data mode) :
    let D := TreeAdjoiningLanguages.HeadResources.atoms data
    let plan := TreeAdjoiningLanguages.HeadResources.plan data mode
    let xs := TreeAdjoiningLanguages.FiniteCosetTable.states (TreeAdjoiningLanguages.FiniteCosetTable.endpoints data.names mode) D act.step
    Certificates e h (TreeAdjoiningLanguages.FiniteCosetTable.restricted xs D act.step) (TreeAdjoiningLanguages.FiniteCosetTable.reindexPlan xs plan) :=
  TreeAdjoiningLanguages.FiniteCosetTable.restrict_certificates _ _ _ data.names data.allNames (ambient_certificates facts)

end TreeAdjoiningLanguages.HeadRuleLayout
