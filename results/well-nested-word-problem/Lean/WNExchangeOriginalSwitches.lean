import WNExchangeAuxiliaryChain

/-! Consecutive switches of every auxiliary slice are among the actual
consecutive switches of the full original signed equation. -/
namespace WellNestedWordProblem.Exchange.OriginalSwitches
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.AuxiliaryChain WellNestedWordProblem.Exchange.Runs
variable {G : Type} [Group G]

def deltas : List (Letter G) → List (Bool × G)
  | [] => []
  | a::as => differences a as

def original : List (Bool×G) → List (Bool×G)
  | [] | [_] => []
  | (b,c)::(e,f)::tail => (if b=e then [] else [(b,c)]) ++ original ((e,f)::tail)

def baseSwitch (x : G) (p : Bool×G) := (p.1,if p.1 then conjugate x p.2 else p.2)

theorem normalized (x p : G) (qs : List (Bool×G)) :
    deltas (conjugators x p qs) = (original qs).map (baseSwitch x) := by
  induction qs generalizing p with
  | nil => rfl
  | cons a qs ih =>
    obtain ⟨b,c⟩ := a
    cases qs with
    | nil => rfl
    | cons a qs =>
      obtain ⟨e,f⟩ := a
      have rest := ih (p*(signed b x*c))
      change differences _ ((_,e)::_) = ((if b=e then [] else [(b,c)]) ++ original ((e,f)::qs)).map (baseSwitch x)
      rw [differences,List.map_append]
      have tail := rest
      change differences _ _ = _ at tail
      rw [tail]
      cases b <;> cases e <;> simp [baseSwitch,conjugate,signed,mul_assoc]

def letters (qs : List (Job G)) := qs.map (fun q => (q.1,q.2.1))

omit [Group G] in
theorem flat_letters (s : Runs G) : letters (flatten s) = s.pre ++ s.picks.flatMap (fun p => p.1::p.2) := by
  simp [letters,flatten,hit,miss,List.map_flatMap,Function.comp_def]

omit [Group G] in
/-- The prefix, including the first chosen occurrence if necessary, and
both ends of any consecutive selected pair surround literal contiguous
parts of the original list of coefficients and signs. -/
theorem runs_cover (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) :
    (∃ tail, letters (flatten ⟨pre,p::ps⟩) = (pre++[p.1])++tail) ∧
    (∀ (a b : Pick G) lead tail, p::ps=lead++a::b::tail →
      ∃ L R, letters (flatten ⟨pre,p::ps⟩) = L ++ (a.1 :: a.2 ++ [b.1]) ++ R) := by
  constructor
  · exact ⟨p.2++ps.flatMap (fun q => q.1::q.2),by simp [flat_letters,List.append_assoc]⟩
  · intro a b lead tail eq
    refine ⟨pre++lead.flatMap (fun q => q.1::q.2),b.2++tail.flatMap (fun q => q.1::q.2),?_⟩
    rw [flat_letters]; simp [eq,List.append_assoc]

theorem delta_pair (s : Bool×G) (xs : List (Letter G)) : s∈deltas xs ↔
    ∃ a b : Letter G, ∃ L R, xs=L++a::b::R ∧ a.2≠b.2 ∧ s=(a.2,a.1⁻¹*b.1) := by
  constructor
  · induction xs with
    | nil => simp [deltas]
    | cons a xs ih =>
      cases xs with
      | nil => simp [deltas,differences]
      | cons b bs =>
        intro h
        rcases List.mem_append.mp h with head | rest
        · have ne : a.2≠b.2 := by intro same; simp [same] at head
          exact ⟨a,b,[],bs,rfl,ne,by simpa [ne] using head⟩
        · obtain ⟨u,v,L,R,eq,ne,hs⟩ := ih rest
          exact ⟨u,v,a::L,R,congrArg (a::·) eq,ne,hs⟩
  · rintro ⟨a,b,L,R,rfl,ne,rfl⟩
    induction L with
    | nil => simp [deltas,differences,ne]
    | cons j js ih =>
      cases js with
      | nil => exact List.mem_append_right _ ih
      | cons k ks => exact List.mem_append_right _ ih

theorem in_slice (L xs R : List (Letter G)) (z : Bool×G) (hz : z∈deltas xs) : z∈deltas (L++xs++R) := by
  obtain ⟨a,b,P,Q,eq,ne,sz⟩ := (delta_pair z xs).mp hz
  exact (delta_pair z _).mpr ⟨a,b,L++P,Q++R,by simp [eq,List.append_assoc],ne,sz⟩

#print axioms normalized
#print axioms in_slice
end WellNestedWordProblem.Exchange.OriginalSwitches
