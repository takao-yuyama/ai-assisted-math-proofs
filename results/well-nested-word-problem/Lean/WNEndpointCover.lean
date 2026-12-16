import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Fold

/-! The finite red cover in §7. For finitely many coordinates we may ask whether
a value equals a point or lies on a specified line. Distinct lines may meet in
any finite set, with no uniform bound on the sizes of the intersections. -/
namespace WellNestedWordProblem.EndpointCover
open scoped BigOperators

inductive Test (L Y : Type*)
  | point (a : Y)
  | line (l : L)

def Test.holds (lines : L → Set Y) : Test L Y → Y → Prop
  | .point b, y => y = b
  | .line l, y => y ∈ lines l

/-- No condition in the list that fails to hold on the whole piece needs to
hold at the selected point. The selected point may depend on the list. -/
def Generic (lines : L → Set Y) (obs : I → X → Y) (Q : Set X) : Prop :=
  ∀ tests : List (I × Test L Y),
    (∀ p ∈ tests, ∃ x ∈ Q, ¬p.2.holds lines (obs p.1 x)) →
    ∃ x ∈ Q, ∀ p ∈ tests, ¬p.2.holds lines (obs p.1 x)

private def fits (lines : L → Set Y) : Option (Test L Y) → Y → Prop
  | none, _ => True
  | some c, y => c.holds lines y

private def dim : Option (Test L Y) → ℕ
  | none => 2
  | some (.line _) => 1
  | some (.point _) => 0

private theorem restrict_cell (lines : L → Set Y)
    (inter : ∀ l m, l ≠ m → (lines l ∩ lines m).Finite)
    (c : Option (Test L Y)) (t : Test L Y)
    (proper : ∃ y, fits lines c y ∧ ¬t.holds lines y) :
    ∃ cells : List (Option (Test L Y)),
      (∀ d ∈ cells, dim d < dim c) ∧
      ∀ y, (fits lines c y ∧ t.holds lines y) ↔ ∃ d ∈ cells, fits lines d y := by
  classical
  cases c with
  | none =>
    refine ⟨[some t], ?_, ?_⟩
    · intro d hd
      obtain rfl := List.mem_singleton.mp hd
      cases t <;> simp [dim]
    · intro y; simp [fits]
  | some c =>
    cases c with
    | point b =>
      obtain ⟨y, rfl, hy⟩ := proper
      refine ⟨[], by simp, ?_⟩
      intro y
      simp only [fits, Test.holds, List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨rfl,h⟩
      exact hy h
    | line l =>
      cases t with
      | point a =>
        by_cases ha : a ∈ lines l
        · refine ⟨[some (.point a)], ?_, ?_⟩
          · intro d hd; obtain rfl := List.mem_singleton.mp hd; simp [dim]
          · intro y; simp [fits,Test.holds]; rintro rfl; exact ha
        · refine ⟨[], by simp, ?_⟩
          intro y
          simp only [fits, Test.holds, List.not_mem_nil, false_and, exists_false, iff_false]
          rintro ⟨h,rfl⟩; exact ha h
      | line m =>
        obtain ⟨y,hy,no⟩ := proper
        have ne : l ≠ m := fun e => no (e ▸ hy)
        let F := (inter l m ne).toFinset
        refine ⟨F.toList.map (fun z => some (Test.point z)), ?_, ?_⟩
        · intro d hd
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hd
          simp [dim]
        · intro z
          simp [fits,Test.holds,F,Set.mem_inter_iff]

private def Covered (G : Set X → Prop) (U : Set X) : Prop :=
  ∃ pieces : List (Set X), (∀ Q ∈ pieces, G Q) ∧
    ∀ x, x ∈ U ↔ ∃ Q ∈ pieces, x ∈ Q

private theorem covered_of_list (G : Set X → Prop) (U : Set X) (ss : List (Set X))
    (each : ∀ Q ∈ ss, Covered G Q)
    (all : ∀ x, x ∈ U ↔ ∃ Q ∈ ss, x ∈ Q) : Covered G U := by
  classical
  let pieces (Q : Set X) := if h : Covered G Q then h.choose else []
  refine ⟨ss.flatMap pieces, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨R,hR,hr⟩ := List.mem_flatMap.mp hQ
    have h := each R hR
    exact h.choose_spec.1 Q (by simpa [pieces,h] using hr)
  · intro x
    rw [all]
    constructor
    · rintro ⟨R,hR,hx⟩
      have h := each R hR
      obtain ⟨Q,hQ,hq⟩ := (h.choose_spec.2 x).mp hx
      exact ⟨Q,List.mem_flatMap.mpr ⟨R,hR,by simpa [pieces,h] using hQ⟩,hq⟩
    · rintro ⟨Q,hQ,hq⟩
      obtain ⟨R,hR,hr⟩ := List.mem_flatMap.mp hQ
      have h := each R hR
      exact ⟨R,hR,(h.choose_spec.2 x).mpr ⟨Q,by simpa [pieces,h] using hr,hq⟩⟩

/-- A finite cover, chosen before any finite list of equations is specified. -/
theorem finite_generic_cover [Fintype I] (lines : L → Set Y)
    (inter : ∀ l m, l ≠ m → (lines l ∩ lines m).Finite)
    (obs : I → X → Y) (red : Set X) :
    ∃ pieces : List (Set X), (∀ Q ∈ pieces, Q.Nonempty ∧ Generic lines obs Q) ∧
      ∀ x, x ∈ red ↔ ∃ Q ∈ pieces, x ∈ Q := by
  classical
  let G (Q : Set X) := Q.Nonempty ∧ Generic lines obs Q
  let total (box : I → Option (Test L Y)) := ∑ i, dim (box i)
  have inductionStep (n : ℕ) : ∀ box : I → Option (Test L Y), total box = n →
      ∀ U : Set X, (∀ x ∈ U, ∀ i, fits lines (box i) (obs i x)) → Covered G U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro box rank U inside
      by_cases nonempty : U.Nonempty
      · by_cases ok : Generic lines obs U
        · exact ⟨[U],fun Q hQ => (List.mem_singleton.mp hQ) ▸ And.intro nonempty ok, by simp⟩
        · unfold Generic at ok
          push Not at ok
          obtain ⟨tests,proper,cover⟩ := ok
          let cut (p : I × Test L Y) : Set X := {x | x ∈ U ∧ p.2.holds lines (obs p.1 x)}
          apply covered_of_list G U (tests.map cut)
          · intro Q hQ
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hQ
            obtain ⟨x,hx,hno⟩ := proper p hp
            obtain ⟨cs,lower,split⟩ := restrict_cell lines inter (box p.1) p.2
              ⟨obs p.1 x,inside x hx p.1,hno⟩
            let inner (c : Option (Test L Y)) : Set X := {y | y ∈ U ∧ fits lines c (obs p.1 y)}
            apply covered_of_list G (cut p) (cs.map inner)
            · intro R hR
              obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hR
              let smaller := Function.update box p.1 c
              have lt : total smaller < total box := by
                apply Finset.sum_lt_sum
                · intro j _
                  by_cases e : j = p.1
                  · subst j; simpa [smaller] using (lower c hc).le
                  · simp [smaller,e]
                · exact ⟨p.1,Finset.mem_univ _,by simpa [smaller] using lower c hc⟩
              apply ih (total smaller) (lt.trans_eq rank) smaller rfl (inner c)
              intro y hy i
              by_cases e : i = p.1
              · subst i; simpa [smaller] using hy.2
              · simpa [smaller,e] using inside y hy.1 i
            · intro y
              constructor
              · rintro ⟨hy,hit⟩
                obtain ⟨c,hc,hv⟩ := (split (obs p.1 y)).mp ⟨inside y hy p.1,hit⟩
                exact ⟨_,List.mem_map_of_mem hc,hy,hv⟩
              · rintro ⟨R,hR,hy⟩
                obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hR
                exact ⟨hy.1,((split _).mpr ⟨c,hc,hy.2⟩).2⟩
          · intro y
            constructor
            · intro hy
              obtain ⟨t,ht,yes⟩ := cover y hy
              exact ⟨_,List.mem_map_of_mem ht,hy,yes⟩
            · rintro ⟨Q,hQ,hy⟩
              obtain ⟨t,_,rfl⟩ := List.mem_map.mp hQ
              exact hy.1
      · refine ⟨[],by simp,?_⟩
        intro x
        simp [show x ∉ U from fun h => nonempty ⟨x,h⟩]
  exact inductionStep _ (fun _ => none) rfl red (by intros; trivial)

#print axioms finite_generic_cover

end WellNestedWordProblem.EndpointCover
