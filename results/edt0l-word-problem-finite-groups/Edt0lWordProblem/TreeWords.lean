import Edt0lWordProblem.Cut
import Edt0lWordProblem.Definitions

/-!
# Independent assignments to a ternary tree

Every slot of a fixed-size assignment occurs in one opening and one
closing block. Changing the slot leaves the three surrounding words fixed.
-/

namespace Edt0lWordProblem

universe u v w

/-- Number of vertices of a full ternary tree of height `h`. -/
def vertices : ℕ → ℕ
  | 0 => 1
  | h+1 => 1 + vertices h + vertices h + vertices h

/-- Two length-`n` representatives for opposite group elements at each label. -/
structure Blocks {X : Type u} {G : Type v} [Group G] (ev : FreeMonoid X →* G)
    (B : Type w) (n : ℕ) where
  pos : B → List X
  neg : B → List X
  pos_len : ∀ x, (pos x).length = n
  neg_len : ∀ x, (neg x).length = n
  inverse : ∀ x, ev (FreeMonoid.ofList (neg x)) = (ev (FreeMonoid.ofList (pos x)))⁻¹
  distinct : Function.Injective fun x => ev (FreeMonoid.ofList (pos x))

namespace Blocks

variable {X : Type u} {G : Type v} [Group G] {ev : FreeMonoid X →* G}
  {B : Type w} {n m : ℕ} (c : Blocks ev B n)

abbrev Words (X : Type u) (B : Type w) (m : ℕ) := (Fin m → B) → List X

def Agree (f g : Fin m → B) (i : Fin m) : Prop :=
  ∀ j, j ≠ i → f j = g j

def PairAt (F : Words X B m) (a b : ℕ) : Prop :=
  ∃ i : Fin m, ∀ f g, Agree f g i → ∃ P Q R : List X,
    P.length = a ∧ a + n + Q.length + n = b ∧
    F f = P ++ c.pos (f i) ++ Q ++ c.neg (f i) ++ R ∧
    F g = P ++ c.pos (g i) ++ Q ++ c.neg (g i) ++ R

private structure Tree (h k : ℕ) (F : Words X B m) : Prop where
  len : ∀ f, (F f).length = vertices h * (n+n)
  unit : ∀ f, ev (FreeMonoid.ofList (F f)) = 1
  fixed : ∀ f g i, Agree f g i → (i.val < k ∨ k + vertices h ≤ i.val) → F f = F g
  extend : ∀ (P R : Words X B m) (a : ℕ),
    (∀ f, (P f).length = a) →
    (∀ f g i, Agree f g i → k ≤ i.val → i.val < k + vertices h →
      P f = P g ∧ R f = R g) →
    Nested (c.PairAt fun f => P f ++ F f ++ R f) n h a (a + vertices h * (n+n))

private theorem build (h k : ℕ) (hk : k + vertices h ≤ m) :
    ∃ F : Words X B m, c.Tree h k F := by
  induction h generalizing k with
  | zero =>
    simp only [vertices] at hk
    let i : Fin m := ⟨k, by omega⟩
    refine ⟨fun f => c.pos (f i) ++ c.neg (f i), ?_, ?_, ?_, ?_⟩
    · simp [vertices, c.pos_len, c.neg_len]
    · simp [c.inverse]
    · intro f g j hfg hj
      simp only [vertices] at hj
      rw [hfg i (by intro e; have := congrArg Fin.val e; dsimp [i] at this; omega)]
    · intro P R a hP hR
      refine .leaf _ _ (by simp [vertices, Nat.add_assoc]) ?_
      refine ⟨i, fun f g hfg => ?_⟩
      obtain ⟨ep,er⟩ := hR f g i hfg le_rfl (by simp [i, vertices])
      exact ⟨P f, [], R f, hP f, by simp [vertices, Nat.add_assoc],
        by simp, by simp [ep,er]⟩
  | succ h ih =>
    rw [vertices] at hk
    let i : Fin m := ⟨k, by omega⟩
    obtain ⟨L, l⟩ := ih (k+1) (by omega)
    obtain ⟨M, mid⟩ := ih (k+1+vertices h) (by omega)
    obtain ⟨T, rt⟩ := ih (k+1+vertices h+vertices h) (by omega)
    let F : Words X B m := fun f =>
      c.pos (f i) ++ L f ++ M f ++ T f ++ c.neg (f i)
    have len : vertices (h+1) * (n+n) =
        n + vertices h * (n+n) + vertices h * (n+n) + vertices h * (n+n) + n := by
      rw [vertices, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have other : ∀ (f g : Fin m → B) j, Agree f g j → k < j.val → f i = g i := by
      intro f g j e hj
      exact e i (by intro x; have := congrArg Fin.val x; dsimp [i] at this; omega)
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · simp [F, c.pos_len, c.neg_len, l.len, mid.len, rt.len, len, Nat.add_assoc]
    · simp [F, c.inverse, l.unit, mid.unit, rt.unit]
    · intro f g j e hj
      rw [vertices] at hj
      have e₀ := e i (by intro x; have := congrArg Fin.val x; dsimp [i] at this; omega)
      simp only [F, e₀, l.fixed f g j e (by omega), mid.fixed f g j e (by omega),
        rt.fixed f g j e (by omega)]
    · intro P R a hP hR
      let d := vertices h * (n+n)
      refine .node (c := a+n+d) (d := a+n+d+d) ?_ ?_ ?_ ?_
      · refine ⟨i, fun f g e => ?_⟩
        obtain ⟨ep,er⟩ := hR f g i e le_rfl (by simp [vertices, i]; omega)
        have e₁ := l.fixed f g i e (by simp [i])
        have e₂ := mid.fixed f g i e (by dsimp [i]; omega)
        have e₃ := rt.fixed f g i e (by dsimp [i]; omega)
        exact ⟨P f, L f ++ M f ++ T f, R f, hP f,
          by simp only [List.length_append, l.len, mid.len, rt.len, len]; omega,
          by simp [F], by simp [F, ep, er, e₁, e₂, e₃]⟩
      · have sub := l.extend (fun f => P f ++ c.pos (f i))
          (fun f => M f ++ T f ++ c.neg (f i) ++ R f) (a+n)
          (by simp [hP,c.pos_len]) (by
            intro f g j e ej ej'
            obtain ⟨ep,er⟩ := hR f g j e (by omega) (by rw [vertices]; omega)
            simp only [ep, er, other f g j e (by omega), mid.fixed f g j e (by omega),
              rt.fixed f g j e (by omega), and_self])
        simpa only [F, List.append_assoc] using sub
      · have sub := mid.extend (fun f => P f ++ c.pos (f i) ++ L f)
          (fun f => T f ++ c.neg (f i) ++ R f) (a+n+d)
          (by simp [hP,c.pos_len,l.len,d,Nat.add_assoc]) (by
            intro f g j e ej ej'
            obtain ⟨ep,er⟩ := hR f g j e (by omega) (by rw [vertices]; omega)
            simp only [ep, er, other f g j e (by omega), l.fixed f g j e (by omega),
              rt.fixed f g j e (by omega), and_self])
        simpa only [F, List.append_assoc] using sub
      · have sub := rt.extend (fun f => P f ++ c.pos (f i) ++ L f ++ M f)
          (fun f => c.neg (f i) ++ R f) (a+n+d+d)
          (by simp [hP,c.pos_len,l.len,mid.len,d,Nat.add_assoc]) (by
            intro f g j e ej ej'
            obtain ⟨ep,er⟩ := hR f g j e (by omega) (by rw [vertices]; omega)
            simp only [ep, er, other f g j e (by omega), l.fixed f g j e (by omega),
              mid.fixed f g j e (by omega), and_self])
        rw [show a + vertices (h+1) * (n+n) - n = a+n+d+d+d by dsimp [d]; omega]
        simpa only [F, List.append_assoc] using sub

/-- Identity words realizing an independent assignment of labels at each vertex. -/
theorem exists_words (h : ℕ) :
    ∃ F : Words X B (vertices h), (∀ f, (F f).length = vertices h * (n+n)) ∧
      (∀ f, ev (FreeMonoid.ofList (F f)) = 1) ∧
      Nested (c.PairAt F) n h 0 (vertices h * (n+n)) := by
  obtain ⟨F, t⟩ := c.build h 0 (m := vertices h) (by omega)
  refine ⟨F, t.len, t.unit, ?_⟩
  simpa using t.extend (fun _ => []) (fun _ => []) 0 (by simp) (by simp)

end Blocks
end Edt0lWordProblem
