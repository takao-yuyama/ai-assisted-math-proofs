import KanazawaSalvati.Restriction

/-! Removing inaccessible nonterminals after productivity reduction. -/

namespace WellNestedWordProblem.MCFG

inductive _root_.WellNestedMCFG.Grammar.Accessible {α N : Type*} (G : WellNestedMCFG.Grammar α N) : N → Prop
  | start : Accessible G G.start
  | body {p : WellNestedMCFG.Rule α N} (hp : p ∈ G.rules) (hhead : Accessible G p.head)
      {A : N} (hA : A ∈ p.body) : Accessible G A

theorem _root_.WellNestedMCFG.Grammar.accessible_closed {α N : Type*} (G : WellNestedMCFG.Grammar α N) :
    G.ClosedForDerivations G.Accessible :=
  fun _ hp _ _ hhead _ hA => .body hp hhead hA

theorem _root_.WellNestedMCFG.Grammar.accessible_restriction_productive {α N : Type*} (G : WellNestedMCFG.Grammar α N)
    (hp : G.Productive) : (G.restrict G.Accessible .start).Productive := by
  intro A
  obtain ⟨ws, hws⟩ := hp A.val
  exact ⟨ws, G.restrict_derives G.Accessible .start G.accessible_closed hws A.property⟩

theorem _root_.WellNestedMCFG.Grammar.accessible_restriction_all {α N : Type*} (G : WellNestedMCFG.Grammar α N) :
    ∀ A : {A // G.Accessible A}, (G.restrict G.Accessible .start).Accessible A := by
  have aux : ∀ A (hA : G.Accessible A),
      (G.restrict G.Accessible .start).Accessible ⟨A, hA⟩ := by
    intro A hA
    induction hA with
    | start => exact .start
    | @body p hp hhead A hA ih =>
      let bs : List {A // G.Accessible A} :=
        p.body.attachWith G.Accessible (fun B hB => .body hp hhead hB)
      let q : WellNestedMCFG.Rule α {A // G.Accessible A} := ⟨⟨p.head, hhead⟩, bs, p.terms⟩
      have hq : q.mapNames Subtype.val = p := by
        change WellNestedMCFG.Rule.mk p.head (bs.map Subtype.val) p.terms = p
        rw [List.attachWith_map_subtype_val]
      have hqmem : q ∈ (G.restrict G.Accessible .start).rules := by
        change q.mapNames Subtype.val ∈ G.rules
        rw [hq]
        exact hp
      have hAmem : (⟨A, WellNestedMCFG.Grammar.Accessible.body hp hhead hA⟩ : {A // G.Accessible A}) ∈ bs := by
        simpa only [bs, List.mem_attachWith] using hA
      exact WellNestedMCFG.Grammar.Accessible.body hqmem ih hAmem
  intro A
  exact aux A.val A.property

def _root_.WellNestedMCFG.Grammar.Reduced {α N : Type*} (G : WellNestedMCFG.Grammar α N) : Prop :=
  G.Productive ∧ ∀ A, G.Accessible A

def _root_.WellNestedMCFG.Grammar.reduce {α N : Type*} (G : WellNestedMCFG.Grammar α N) (hne : G.language.Nonempty) :
    WellNestedMCFG.Grammar α {A : {A // G.ProductiveNT A} //
      (G.restrict G.ProductiveNT (G.productive_start hne)).Accessible A} :=
  (G.restrict G.ProductiveNT (G.productive_start hne)).restrict
    (G.restrict G.ProductiveNT (G.productive_start hne)).Accessible .start

theorem _root_.WellNestedMCFG.Grammar.reduce_reduced {α N : Type*} (G : WellNestedMCFG.Grammar α N) (hne : G.language.Nonempty) :
    (G.reduce hne).Reduced :=
  ⟨(G.restrict G.ProductiveNT (G.productive_start hne)).accessible_restriction_productive
      (G.productive_restriction hne),
    (G.restrict G.ProductiveNT (G.productive_start hne)).accessible_restriction_all⟩

theorem _root_.WellNestedMCFG.Grammar.reduce_language {α N : Type*} (G : WellNestedMCFG.Grammar α N) (hne : G.language.Nonempty) :
    (G.reduce hne).language = G.language := by
  rw [WellNestedMCFG.Grammar.reduce, WellNestedMCFG.Grammar.restrict_language, WellNestedMCFG.Grammar.restrict_language]
  · exact G.productive_closed
  · exact (G.restrict G.ProductiveNT (G.productive_start hne)).accessible_closed

theorem _root_.WellNestedMCFG.Grammar.reduce_wellNested {α N : Type*} {G : WellNestedMCFG.Grammar α N} (h : G.WellNested)
    (hne : G.language.Nonempty) : (G.reduce hne).WellNested :=
  WellNestedMCFG.Grammar.restrict_wellNested (WellNestedMCFG.Grammar.restrict_wellNested h _ _) _ _

end WellNestedWordProblem.MCFG
