import WNQuotientPhysicalSlots
import WNQuotientPeriodicGaps

/-! Erasing any of the tagged alphabets in a physical slot template cuts
the retained subsequence into the receiver's gaps and the replacement
strings, in exactly the order in which the slot names occur. -/
namespace WellNestedWordProblem.Quotient.WordSegments
open WellNestedMCFG WellNestedWordProblem.Quotient.SlotTemplate WellNestedWordProblem.Quotient.PhysicalSlots
variable {T B : Type}

structure Segments (B : Type) where
  front : Word B
  rest : List (Nat × Word B)

def split (f : T→Option B) : List (T⊕Nat)→Segments B
  | [] => ⟨[],[]⟩
  | .inl a::w => let q := split f w; ⟨(f a).toList++q.front,q.rest⟩
  | .inr j::w => let q := split f w; ⟨[],(j,q.front)::q.rest⟩

def keys (s : Segments B) := s.rest.map Prod.fst
def gaps (s : Segments B) := s.front::s.rest.map Prod.snd
def words (s : Segments B) (slots : Nat→Word B) :=
  s.front::s.rest.flatMap (fun (j,w) => [slots j,w])

theorem key_order (f : T→Option B) (w : List (T⊕Nat)) : keys (split f w)=ids w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | inl a => exact ih
    | inr j => exact congrArg (List.cons j) ih

theorem read (f : T→Option B) (w : List (T⊕Nat)) (v : Nat→Word T) :
    (place v w).filterMap f=(words (split f w) (fun j => (v j).filterMap f)).flatten := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | inl a =>
      cases h : f a <;> simpa [place,split,words,h,List.singleton,List.append_assoc] using
        congrArg (List.append (f a).toList) ih
    | inr j =>
      simpa [place,split,words,List.append_assoc] using congrArg (List.append ((v j).filterMap f)) ih

theorem of_gap (s : Segments B) (v : Nat→Word B) {g : Word B} (inside : g∈gaps s) :
    g<:+:(words s v).flatten := by
  apply List.infix_of_mem_flatten
  rcases List.mem_cons.mp inside with rfl|rest
  · exact List.mem_cons_self ..
  · obtain ⟨⟨j,g⟩,member,rfl⟩ := List.mem_map.mp rest
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(j,g),member,by simp⟩)

theorem of_slot (s : Segments B) (v : Nat→Word B) {j : Nat} (inside : j∈keys s) :
    v j<:+:(words s v).flatten := by
  obtain ⟨⟨j,w⟩,mem,rfl⟩ := List.mem_map.mp inside
  exact List.infix_of_mem_flatten (List.mem_cons_of_mem s.front
    (List.mem_flatMap.mpr ⟨(j,w),mem,by simp⟩))

theorem same_projection (f : T→Option B) (w : List (T⊕Nat)) (v u : Nat→Word T)
    (eq : ∀j,(v j).filterMap f=(u j).filterMap f) :
    (place v w).filterMap f=(place u w).filterMap f := by rw [read,read,funext eq]

theorem gaps_length (s : Segments B) : (gaps s).length=(keys s).length+1 := by simp [gaps,keys]

#print axioms read
#print axioms of_gap
end WellNestedWordProblem.Quotient.WordSegments
