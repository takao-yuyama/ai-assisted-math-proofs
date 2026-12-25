import Mcflwn.AhoBridge

/-! A table sequence is chosen once, in reverse order, before any branching.
Popping a table expands one working letter and copies the remaining stack to
all letters of its image. The bottom flag allows only terminals to steps_finish. -/
namespace Mcflwn.EDTIndexed

open Edt0lWordProblem Marsh.Aho1968
variable {α : Type} [Finite α] (s : System α)
attribute [local instance] System.finiteNonterminal System.finiteTable
open scoped Classical

abbrev A := α ⊕ s.Nonterminal
abbrev N := Option (Option (A s))
abbrev F := Option s.Table

def atom (x : A s) : N s := some (some x)
def initial : A s := .inr s.start
def letters (d : s.Table) (x : A s) : List (A s) := (s.table d (FreeMonoid.of x)).toList

noncomputable def all (X : Type) [Finite X] : List X :=
  (Fintype.ofFinite X).elems.toList

theorem mem_all {X : Type} [Finite X] (x : X) : x ∈ all X :=
  Finset.mem_toList.mpr ((Fintype.ofFinite X).complete x)

noncomputable def ordinary : List (N s × Text α (N s) (F s)) :=
  [(none,[.inr (some none,[none])]), (some none,[.inr (atom s (initial s),[])])] ++
    (all s.Table).map (fun d => (some none,[.inr (some none,[some d])]))

noncomputable def index : F s → List (N s × Marsh.AhoNormalization.Text α (N s))
  | none => (all α).map (fun l => (atom s (.inl l),[.inl l]))
  | some d => (all (A s)).map (fun x =>
      (atom s x, (letters s d x).map (fun y => .inr (atom s y))))

noncomputable def tables : Tables (N s) (F s) α := ⟨none, ordinary s, index s⟩

def run : List (F s) → List (A s) → List (A s)
  | [], xs => xs
  | none :: _, xs => xs
  | some d :: σ, xs => run σ (xs.flatMap (letters s d))

omit [Finite α] in
theorem run_append (σ : List (F s)) (xs ys : List (A s)) :
    run s σ (xs ++ ys) = run s σ xs ++ run s σ ys := by
  induction σ generalizing xs ys with
  | nil => rfl
  | cons f σ ih =>
    cases f with
    | none => rfl
    | some d => simp only [run, List.flatMap_append, ih]

def CanChooseTables (σ : List (F s)) (w : List α) : Prop :=
  ∃ ts : List s.Table, run s (ts.map some ++ σ) [initial s] = w.map Sum.inl

def Produces : N s → List (F s) → List α → Prop
  | none, _, w => CanChooseTables s [none] w
  | some none, σ, w => CanChooseTables s σ w
  | some (some x), σ, w => run s σ [x] = w.map Sum.inl

def atoms (σ : List (F s)) (xs : List (A s)) : Form α (N s) (F s) :=
  xs.map (fun x => .inr (atom s x, σ))

omit [Finite α] in
theorem run_eq_of_reads_atoms (σ : List (F s)) (xs : List (A s)) (w : List α)
    (h : Reads (Produces s) (atoms s σ xs) w) : run s σ xs = w.map Sum.inl := by
  induction xs generalizing w with
  | nil => cases h; cases σ with
    | nil => rfl
    | cons f σ => cases f with
      | none => rfl
      | some d =>
        have h : ∀ σ, run s σ [] = [] := by
          intro σ
          induction σ with
          | nil => rfl
          | cons f σ ih => cases f <;> first | exact ih | rfl
        exact h σ
  | cons x xs ih =>
    cases h with
    | node hx hs =>
      rw [← List.singleton_append, run_append, List.map_append]
      exact congrArg₂ (· ++ ·) hx (ih _ hs)

theorem produces_of_expand {a : N s} {σ : List (F s)} {p : Form α (N s) (F s)} {w : List α}
    (e : Expand (tables s).rules a σ p) (h : Reads (Produces s) p w) : Produces s a σ w := by
  cases e with
  | ordinary e =>
    have he := (Tables.ordinary_mem _ _ _).mp e
    simp only [tables, ordinary, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, Prod.mk.injEq] at he
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨d,_,rfl,rfl⟩
    · obtain ⟨ts,ht⟩ := (show CanChooseTables s (none::σ) w from h.single)
      refine ⟨ts,?_⟩
      have drop (ds : List s.Table) :
          run s (ds.map some ++ [none]) [initial s] =
            run s (ds.map some ++ none::σ) [initial s] := by
        have aux (xs : List (A s)) : run s (ds.map some ++ [none]) xs =
            run s (ds.map some ++ none::σ) xs := by
          induction ds generalizing xs with
          | nil => rfl
          | cons d ds ih => exact ih _
        exact aux _
      exact (drop ts).trans ht
    · exact ⟨[],h.single⟩
    · obtain ⟨ts,ht⟩ := (show CanChooseTables s (some d :: σ) w from h.single)
      exact ⟨ts ++ [d],by simpa using ht⟩
  | @index f rhs σ e =>
    have he := (Tables.index_mem _ _ _ _).mp e
    cases f with
    | none =>
      simp only [tables,index,List.mem_map,Prod.mk.injEq] at he
      obtain ⟨l,_,rfl,rfl⟩ := he
      cases h with
      | lit h => cases h; rfl
    | some d =>
      simp only [tables,index,List.mem_map,Prod.mk.injEq] at he
      obtain ⟨x,_,rfl,rfl⟩ := he
      change run s (some d :: σ) [x] = w.map Sum.inl
      rw [run, List.flatMap_singleton]
      apply run_eq_of_reads_atoms
      simpa [atoms,Marsh.AhoNormalization.instantiate,Marsh.AhoNormalization.attach,List.map_map,
        Function.comp_def] using h

theorem steps_pop (d : s.Table) (σ : List (F s)) (xs : List (A s)) :
    Steps (tables s).rules (atoms s (some d :: σ) xs)
      (atoms s σ (xs.flatMap (letters s d))) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    have he : .index (some d) (atom s x) ((letters s d x).map (fun y => .inr (atom s y))) ∈
        (tables s).rules := by
      apply (Tables.index_mem _ _ _ _).mpr
      exact List.mem_map.mpr ⟨x,mem_all _,rfl⟩
    have h : Steps (tables s).rules [.inr (atom s x, some d :: σ)] (atoms s σ (letters s d x)) := by
      simpa [atoms,Marsh.AhoNormalization.instantiate,Marsh.AhoNormalization.attach,List.map_map,
        Function.comp_def] using expand_once (Expand.index (σ := σ) he)
    rw [List.flatMap_cons, atoms, atoms, List.map_append]
    exact steps_append h ih

theorem steps_finish (w : List α) :
    Steps (tables s).rules (atoms s [none] (w.map Sum.inl)) (w.map Sum.inl) := by
  induction w with
  | nil => exact .refl
  | cons l w ih =>
    have he : .index none (atom s (.inl l)) [.inl l] ∈ (tables s).rules := by
      apply (Tables.index_mem _ _ _ _).mpr
      exact List.mem_map.mpr ⟨l,mem_all _,rfl⟩
    exact steps_append (expand_once (Expand.index (σ := []) he)) ih

theorem steps_of_run_eq (ts : List s.Table) (xs : List (A s)) (w : List α)
    (h : run s (ts.map some ++ [none]) xs = w.map Sum.inl) :
    Steps (tables s).rules (atoms s (ts.map some ++ [none]) xs) (w.map Sum.inl) := by
  induction ts generalizing xs with
  | nil => change xs = _ at h; rw [h]; exact steps_finish s w
  | cons d ts ih => exact (steps_pop s d _ xs).trans (ih _ h)

theorem steps_push (ts : List s.Table) (σ : List (F s)) :
    Steps (tables s).rules [.inr (some none, σ)] [.inr (some none,ts.map some ++ σ)] := by
  induction ts generalizing σ with
  | nil => exact .refl
  | cons d ts ih =>
    have he : .ordinary (some none) [.inr (some none,[some d])] ∈ (tables s).rules := by
      apply (Tables.ordinary_mem _ _ _).mpr
      exact List.mem_append_right _ (List.mem_map.mpr ⟨d,mem_all _,rfl⟩)
    have h := (ih σ).trans (expand_once (Expand.ordinary (σ := ts.map some ++ σ) he))
    exact h

theorem generates_of_canChooseTables {w : List α} (h : CanChooseTables s [none] w) :
    Generates (tables s).rules none [] w := by
  obtain ⟨ts,ht⟩ := h
  have h₁ : .ordinary none [.inr (some none,[none])] ∈ (tables s).rules :=
    (Tables.ordinary_mem _ _ _).mpr (by simp [tables,ordinary])
  have h₂ : .ordinary (some none) [.inr (atom s (initial s),[])] ∈ (tables s).rules :=
    (Tables.ordinary_mem _ _ _).mpr (by simp [tables,ordinary])
  exact (expand_once (Expand.ordinary (σ := []) h₁)).trans
    ((steps_push s ts [none]).trans ((expand_once (Expand.ordinary h₂)).trans (steps_of_run_eq s ts _ w ht)))

omit [Finite α] in
theorem toList_table_ofList (d : s.Table) (xs : List (A s)) :
    (s.table d (FreeMonoid.ofList xs)).toList = xs.flatMap (letters s d) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [FreeMonoid.ofList_cons,map_mul,FreeMonoid.toList_mul,ih]
    rfl

omit [Finite α] in
theorem run_map_some_append_none (ts : List s.Table) (xs : List (A s)) :
    run s (ts.map some ++ [none]) xs =
      (ts.foldl (fun v d => s.table d v) (FreeMonoid.ofList xs)).toList := by
  induction ts generalizing xs with
  | nil => rfl
  | cons d ts ih =>
    simp only [List.map_cons,List.cons_append,run,List.foldl_cons,ih,← toList_table_ofList,
      FreeMonoid.ofList_toList]

theorem mem_language_iff_generates (w : List α) :
    w ∈ s.language ↔ Generates (tables s).rules (tables s).start [] w := by
  have he : w ∈ s.language ↔ CanChooseTables s [none] w := by
    rw [System.mem_language, CanChooseTables]
    apply exists_congr
    intro ts
    rw [run_map_some_append_none]
    change s.derive ts = _ ↔ (s.derive ts).toList = _
    rw [← FreeMonoid.toList.injective.eq_iff,FreeMonoid.toList_map,FreeMonoid.toList_ofList]
  exact he.trans ⟨generates_of_canChooseTables s, fun h => Reads.of_generates (fun _ _ _ _ => produces_of_expand s) h⟩

end Mcflwn.EDTIndexed

namespace Mcflwn

theorem IsEDT0L.isIndexed {α : Type} [Finite α] {L : Set (List α)} (h : IsEDT0L L) :
    IsIndexed L := by
  obtain ⟨s,hs⟩ := h
  let : Finite s.Nonterminal := s.finiteNonterminal
  let : Finite s.Table := s.finiteTable
  refine ⟨EDTIndexed.N s,EDTIndexed.F s,inferInstance,inferInstance,EDTIndexed.tables s,?_⟩
  intro w
  exact (show w ∈ L ↔ w ∈ s.language by rw [hs]; rfl).trans (EDTIndexed.mem_language_iff_generates s w)

end Mcflwn
