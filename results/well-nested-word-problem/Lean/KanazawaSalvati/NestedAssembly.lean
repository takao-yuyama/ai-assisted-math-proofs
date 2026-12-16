import KanazawaSalvati.NestedOrder
import KanazawaSalvati.Padding

/-! Binary insertion assembles any finite noncrossing order of complete tuples. -/

namespace WellNestedWordProblem.MCFG

def colorProjection {α : Type*} (i : ℕ) (xs : List (ℕ × α)) : List α :=
  (xs.filter (fun p => p.1 == i)).map Prod.snd

theorem colorProjection_append {α : Type*} (i : ℕ) (xs ys : List (ℕ × α)) :
    colorProjection i (xs ++ ys) = colorProjection i xs ++ colorProjection i ys := by
  simp [colorProjection]

theorem colorProjection_eq {α : Type*} (i : ℕ) (xs : List (ℕ × α))
    (h : ∀ p ∈ xs, p.1 = i) : colorProjection i xs = xs.map Prod.snd := by
  unfold colorProjection
  rw [List.filter_eq_self.mpr (by simpa only [beq_iff_eq] using h)]

theorem colorProjection_nil {α : Type*} (i : ℕ) (xs : List (ℕ × α))
    (h : ∀ p ∈ xs, p.1 ≠ i) : colorProjection i xs = [] := by
  unfold colorProjection
  rw [List.filter_eq_nil_iff.mpr (by simpa only [beq_iff_eq] using h)]
  rfl

theorem universalTuples_nested_assembly {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ}
    (args : List (WellNestedMCFG.Tuple α)) (hargs : ∀ i, UniversalTuples M r (pad r (args.getD i [])))
    (xs : List (ℕ × WellNestedMCFG.Word α)) (hc : WellNestedMCFG.NoAlternation (xs.map Prod.fst))
    (hp : ∀ i, colorProjection i xs = [] ∨ colorProjection i xs = args.getD i [])
    (hlen : xs.length ≤ r) : UniversalTuples M r (pad r (xs.map Prod.snd)) := by
  induction hl : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    by_cases he : xs = []
    · subst xs; simpa [pad] using (UniversalTuples.empty (M := M) (r := r))
    have hm : xs.map Prod.fst ≠ [] := by simpa using he
    obtain ⟨a, bef, aft, k, hk, heq, hbef, haft⟩ := hc.interval hm
    rw [List.append_assoc] at heq
    obtain ⟨before, tail, hxs, hb, ht⟩ := List.map_eq_append_iff.mp heq
    obtain ⟨block, after, htail, hblock, ha⟩ := List.map_eq_append_iff.mp ht
    subst tail
    subst xs
    simp only [← List.append_assoc] at hc hp hl hlen
    have hbb : ∀ p ∈ before, p.1 ≠ a := by
      intro p hp he
      exact hbef (hb ▸ List.mem_map.mpr ⟨p, hp, he⟩)
    have haa : ∀ p ∈ after, p.1 ≠ a := by
      intro p hp he
      exact haft (ha ▸ List.mem_map.mpr ⟨p, hp, he⟩)
    have hbl : ∀ p ∈ block, p.1 = a := by
      intro p hp
      have hv := hblock ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      exact (List.mem_replicate.mp hv).2
    have hbLen : block.length = k := by
      have hh := congrArg List.length hblock
      simpa using hh
    have hnon : block.map Prod.snd ≠ [] := by
      intro hh
      have := congrArg List.length hh
      simp only [List.length_map, List.length_nil] at this
      omega
    have hproj : colorProjection a (before ++ block ++ after) = block.map Prod.snd := by
      simp [colorProjection_append, colorProjection_nil a before hbb,
        colorProjection_nil a after haa, colorProjection_eq a block hbl]
    have harg : block.map Prod.snd = args.getD a [] := by
      rcases hp a with hp | hp
      · exact False.elim (hnon (hproj.symm.trans hp))
      · exact hproj.symm.trans hp
    have hsub : (before ++ after).Sublist (before ++ block ++ after) := by
      simpa only [List.append_assoc] using
        (List.Sublist.refl before).append ((List.sublist_append_right block after))
    have hc' : WellNestedMCFG.NoAlternation ((before ++ after).map Prod.fst) := hc.sublist (hsub.map _)
    have hp' : ∀ i, colorProjection i (before ++ after) = [] ∨
        colorProjection i (before ++ after) = args.getD i [] := by
      intro i
      by_cases he : i = a
      · subst i
        exact Or.inl (by simp [colorProjection_append, colorProjection_nil a before hbb,
          colorProjection_nil a after haa])
      · have hblock0 : colorProjection i block = [] :=
          colorProjection_nil i block (fun p hp => by have := hbl p hp; omega)
        have hh : colorProjection i (before ++ block ++ after) =
            colorProjection i (before ++ after) := by simp [colorProjection_append, hblock0]
        exact hh ▸ hp i
    have hsmall : (before ++ after).length < n := by
      simp only [List.length_append] at hl ⊢
      omega
    have hlen' : (before ++ after).length ≤ r := by
      have hh := hsub.length_le
      omega
    have hd := ih _ hsmall (before ++ after) hc' hp' hlen' rfl
    have htotal : ((before ++ after).map Prod.snd).length + (block.map Prod.snd).length ≤ r := by
      simp only [List.length_map, List.length_append] at hlen ⊢
      omega
    have hout := hd.insert_pad (harg.symm ▸ hargs a) hnon htotal before.length
      (by simp)
    have heout : insertTuple ((before ++ after).map Prod.snd) (block.map Prod.snd)
        before.length = (before ++ block ++ after).map Prod.snd := by
      have hbefore : (before.map Prod.snd).length = before.length := by simp
      rw [← hbefore]
      simp [insertTuple, List.map_append, List.append_assoc]
    rw [heout] at hout
    simpa only [List.append_assoc] using hout

end WellNestedWordProblem.MCFG
