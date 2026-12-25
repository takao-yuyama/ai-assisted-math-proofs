import Mcflwn.Definitions
import Marsh.WellNested.IndexedSimulation

/-! The original Aho syntax rewrites individual occurrences. We interpret sentential
forms by concatenating the outputs of their symbols and use reverse induction on
rewriting steps to prove soundness. -/
namespace Mcflwn

open Marsh.Aho1968
variable {N F T : Type}

inductive Reads (P : N → List F → List T → Prop) : Form T N F → List T → Prop
  | nil : Reads P [] []
  | lit {a p w} : Reads P p w → Reads P (.inl a :: p) (a :: w)
  | node {a σ p x y} : P a σ x → Reads P p y → Reads P (.inr (a,σ) :: p) (x ++ y)

namespace Reads

variable {P : N → List F → List T → Prop}

theorem append {p r : Form T N F} {x y : List T} (h : Reads P p x) (k : Reads P r y) :
    Reads P (p ++ r) (x ++ y) := by
  induction h with
  | nil => exact k
  | lit _ ih => exact .lit ih
  | node h _ ih => rw [List.append_assoc]; exact .node h ih

theorem exists_of_append (p r : Form T N F) {w : List T} (h : Reads P (p ++ r) w) :
    ∃ x y, w = x ++ y ∧ Reads P p x ∧ Reads P r y := by
  induction p generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,h⟩
  | cons s p ih =>
    cases s with
    | inl a =>
      cases h with
      | lit h =>
        obtain ⟨x,y,rfl,hx,hy⟩ := ih h
        exact ⟨a::x,y,rfl,.lit hx,hy⟩
    | inr a =>
      cases h with
      | node h₁ h₂ =>
        obtain ⟨x,y,rfl,hx,hy⟩ := ih h₂
        exact ⟨_,y,List.append_assoc _ _ _ |>.symm, .node h₁ hx,hy⟩

theorem single {a : N} {σ : List F} {w : List T} (h : Reads P [.inr (a,σ)] w) : P a σ w := by
  cases h with
  | node h k => cases k; simpa using h

theorem map_inl (w : List T) : Reads P (w.map Sum.inl) w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .lit ih

theorem of_steps {G : Grammar N F T} (closed : ∀ a σ p w, Expand G a σ p → Reads P p w → P a σ w)
    {p r : Form T N F} {w : List T} (h : Steps G p r) (hr : Reads P r w) : Reads P p w := by
  induction h generalizing w with
  | refl => exact hr
  | tail _ h ih =>
    apply ih
    cases h with
    | occurrence l r e =>
      obtain ⟨x,y,rfl,hl,hy⟩ := exists_of_append _ _ hr
      obtain ⟨u,v,rfl,hm,hv⟩ := exists_of_append _ _ hl
      rw [List.append_assoc]
      exact hm.append (.node (closed _ _ _ _ e hv) hy)

theorem of_generates {G : Grammar N F T} (closed : ∀ a σ p w, Expand G a σ p → Reads P p w → P a σ w)
    {a : N} {σ : List F} {w : List T} (h : Generates G a σ w) : P a σ w :=
  (of_steps closed h (map_inl w)).single

end Reads

theorem steps_append {G : Grammar N F T} {p q r s : Form T N F}
    (h : Steps G p q) (k : Steps G r s) : Steps G (p ++ r) (q ++ s) := by
  have h₁ : Steps G (p ++ r) (q ++ r) := by simpa using steps_context h [] r
  have h₂ : Steps G (q ++ r) (q ++ s) := by simpa using steps_context k q []
  exact h₁.trans h₂

namespace Normal

open Marsh.ReturnReplay (Rule Derives)

variable [Finite N] [Finite F] [Finite T]
open scoped Classical

def ordinary : Rule N F T → Option (N × Text T N F)
  | .finish a w => some (a,w.map Sum.inl)
  | .pass a b => some (a,[.inr (b,[])])
  | .branch a b c => some (a,[.inr (b,[]),.inr (c,[])])
  | .push a b f => some (a,[.inr (b,[f])])
  | .pop .. => none

def index [DecidableEq F] (f : F) : Rule N F T → Option (N × Marsh.AhoNormalization.Text T N)
  | .pop a g b => if f = g then some (a,[.inr b]) else none
  | _ => none

variable (R : Marsh.ReturnReplay.Grammar N F T) (bound : ∀ a w, R (.finish a w) → w.length ≤ 1)

noncomputable def rules : List (Rule N F T) :=
  (Marsh.AhoNormalization.bounded_rules_finite R bound).toFinset.toList

noncomputable def tables (a : N) : Tables N F T where
  start := a
  ordinary := (rules R bound).filterMap ordinary
  index f := (rules R bound).filterMap (index f)

theorem mem_rules (p : Rule N F T) : p ∈ rules R bound ↔ R p := by simp [rules]

theorem derives_of_expand (start : N) {a : N} {σ : List F} {p : Form T N F} {w : List T}
    (e : Expand (tables R bound start).rules a σ p) (h : Reads (Derives R) p w) :
    Derives R a σ w := by
  cases e with
  | ordinary e =>
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ((Tables.ordinary_mem _ _ _).mp e)
    have hR := (mem_rules R bound r).mp hr
    cases r <;> simp [ordinary] at he
    · obtain ⟨rfl,rfl⟩ := he
      simp [List.map_map, Function.comp_def, attach] at h
      have h' : ∀ v w, Reads (Derives R) (v.map Sum.inl) w → v = w := by
        intro v w hv
        induction v generalizing w with
        | nil => cases hv; rfl
        | cons x xs ih => cases hv with | lit h => exact congrArg (x::·) (ih _ h)
      rw [← h' _ _ h]
      exact .finish hR
    · obtain ⟨rfl,rfl⟩ := he
      exact .pass hR h.single
    · obtain ⟨rfl,rfl⟩ := he
      cases h with
      | node h₁ h₂ => exact .branch hR h₁ h₂.single
    · obtain ⟨rfl,rfl⟩ := he
      exact .push hR h.single
  | index e =>
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ((Tables.index_mem _ _ _ _).mp e)
    have hR := (mem_rules R bound r).mp hr
    cases r <;> simp [index] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact .pop hR h.single

theorem generates_of_derives (start : N) {a : N} {σ : List F} {w : List T} (h : Derives R a σ w) :
    Generates (tables R bound start).rules a σ w := by
  have ord (r : Rule N F T) (hr : R r) (a : N) (rhs : Text T N F) (e : ordinary r = some (a,rhs))
      (σ : List F) : Expand (tables R bound start).rules a σ (rhs.map (attach σ)) :=
    .ordinary ((Tables.ordinary_mem _ _ _).mpr (List.mem_filterMap.mpr
      ⟨r,(mem_rules R bound r).mpr hr,e⟩))
  induction h with
  | @finish a w σ h =>
    have he := expand_once (ord _ h a (w.map Sum.inl) rfl σ)
    simpa [Generates, List.map_map, Function.comp_def, attach] using he
  | @pass a b σ w h _ ih => exact (expand_once (ord _ h a _ rfl σ)).trans ih
  | @branch a b c σ x y h _ _ ih₁ ih₂ =>
    rw [Generates, List.map_append]
    exact (expand_once (ord _ h a _ rfl σ)).trans (steps_append ih₁ ih₂)
  | @push a b f σ w h _ ih => exact (expand_once (ord _ h a _ rfl σ)).trans ih
  | @pop a b f σ w h _ ih =>
    have he : .index f a [.inr b] ∈ (tables R bound start).rules :=
      (Tables.index_mem _ _ _ _).mpr (List.mem_filterMap.mpr
        ⟨_,(mem_rules R bound _).mpr h,by simp [index]⟩)
    exact (expand_once (Expand.index he)).trans ih

end Normal

theorem isMCFL_and_isIndexed_of_isWellNestedMCFL {α : Type} [Finite α] {L : Set (List α)}
    (h : WellNestedMCFG.IsWellNestedMCFL L) : IsMCFL L ∧ IsIndexed L := by
  obtain ⟨n,G,hn,rfl⟩ := h
  refine ⟨⟨Finset.univ.sup G.arity,n,G,fun A => Finset.le_sup (Finset.mem_univ A),rfl⟩,?_⟩
  obtain ⟨s,hs,a,R,bound,eq⟩ := Marsh.MCFG.Grammar.exists_normalized_indexed_grammar G hn
  let : Finite s := hs.to_subtype
  exact ⟨s,s,inferInstance,inferInstance,Normal.tables R bound a,fun w =>
    ⟨fun hw => Normal.generates_of_derives R bound a ((eq w).mpr hw),
     fun hw => (eq w).mp (Reads.of_generates (fun _ _ _ _ => Normal.derives_of_expand R bound a) hw)⟩⟩

end Mcflwn
