import ScaledWitness
import GridRounding

namespace TreeAdjoiningLanguages.ScaledWitness
open TreeAdjoiningLanguages.KSObstruction MullerSchupp.GridRounding

private theorem three_arcs {f : Nat → Int} {p q n i j k l : Nat}
    (closed : f n = f 0)
    (up : ∀ a b, a ≤ b → b ≤ p → f a ≤ f b)
    (down : ∀ a b, p ≤ a → a ≤ b → b ≤ q → f b ≤ f a)
    (last : ∀ a b, q ≤ a → a ≤ b → b ≤ n → f a ≤ f b)
    (ord : InOrder n i j k l) : DiagonalsMeet (f i) (f j) (f k) (f l) := by
  obtain ⟨ij,jk,kl,ln⟩ := ord
  have h₁ : f i ≤ f j ∨ f k ≤ f l ∨ f k ≤ f j := by
    by_cases h : j ≤ p
    · exact Or.inl (up i j ij h)
    by_cases t : q ≤ k
    · exact Or.inr (Or.inl (last k l t kl ln))
    exact Or.inr (Or.inr (down j k (by omega) jk (by omega)))
  have h₂ : f j ≤ f k ∨ f j ≤ f i ∨ f l ≤ f k ∨ f l ≤ f i := by
    by_cases h : k ≤ p
    · exact Or.inl (up j k jk h)
    by_cases t : q ≤ j
    · exact Or.inl (last j k t jk (by omega))
    by_cases u : p ≤ i
    · exact Or.inr (Or.inl (down i j u ij (by omega)))
    by_cases v : l ≤ q
    · exact Or.inr (Or.inr (Or.inl (down k l (by omega) kl v)))
    have h₃ := last l n (by omega) ln (by omega)
    have h₄ := up 0 i (by omega) (by omega)
    exact Or.inr (Or.inr (Or.inr (by omega)))
  unfold DiagonalsMeet
  omega

private theorem pref_nonneg {A : Type} (f : A → Int) (xs : List A)
    (good : ∀ a ∈ xs, 0 ≤ f a) {i j : Nat} (ij : i ≤ j) :
    total f (xs.take i) ≤ total f (xs.take j) := by
  induction xs generalizing i j with
  | nil => simp [total]
  | cons a xs ih =>
    have ha := good a (by simp)
    have tailgood : ∀ s ∈ xs, 0 ≤ f s := fun s h => good s (by simp [h])
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        have h := ih tailgood (i := 0) (j := j) (by omega)
        simp only [List.take_zero,total] at h
        simp only [List.take_zero,List.take_succ_cons,total]; omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have h := ih tailgood (i := i) (j := j) (by omega)
        simp only [List.take_succ_cons,total]; omega

private theorem neg_total {A : Type} (f : A → Int) (xs : List A) :
    total (fun u => -f u) xs = -total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih]; omega

private theorem pref_nonpos {A : Type} (f : A → Int) (xs : List A)
    (good : ∀ a ∈ xs, f a ≤ 0) {i j : Nat} (ij : i ≤ j) :
    total f (xs.take j) ≤ total f (xs.take i) := by
  have h := pref_nonneg (fun a => -f a) xs (fun a ha => by have := good a ha; omega) ij
  simp only [neg_total] at h
  omega

private theorem phase_meet {A : Type} (f : A → Int) (a b c : List A)
    (posit : ∀ x ∈ a++c, 0 ≤ f x) (negat : ∀ x ∈ b, f x ≤ 0)
    (closed : total f (a++b++c) = 0)
    {i j k l : Nat} (ord : InOrder (a++b++c).length i j k l) :
    let g := fun n => total f ((a++b++c).take n)
    DiagonalsMeet (g i) (g j) (g k) (g l) := by
  let g := fun n => total f ((a++b++c).take n)
  have first {n : Nat} (hn : n ≤ a.length) : g n = total f (a.take n) := by
    simp only [g,List.append_assoc,List.take_append_of_le_length hn]
  have middle {n : Nat} (lo : a.length ≤ n) (hi : n ≤ a.length+b.length) :
      g n = total f a + total f (b.take (n-a.length)) := by
    have mid : n-a.length ≤ b.length := by omega
    simp only [g,List.append_assoc,List.take_append, List.take_of_length_le lo,
      Nat.sub_eq_zero_of_le mid, List.take_zero, total, Int.add_zero,
      total_append]
  have final {n : Nat} (hn : a.length+b.length ≤ n) :
      g n = total f (a++b) + total f (c.take (n-(a.length+b.length))) := by
    have ab : (a++b).length ≤ n := by simpa using hn
    change total f (((a++b)++c).take n) = _
    rw [List.take_append, List.take_of_length_le ab, total_append, List.length_append]
  change DiagonalsMeet (g i) (g j) (g k) (g l)
  apply three_arcs (f := g) (p := a.length) (q := a.length+b.length) (n := (a++b++c).length)
    (by simpa only [g, List.take_length, List.take_zero,total] using closed) _ _ _ ord
  · intro s t st ht
    rw [first (by omega : s ≤ a.length), first ht]
    exact pref_nonneg f a (fun x hx => posit x (List.mem_append_left _ hx)) st
  · intro s t hs st ht
    rw [middle hs (by omega), middle (by omega) ht]
    have h := pref_nonpos f b negat (Nat.sub_le_sub_right st a.length)
    omega
  · intro s t hs st ht
    rw [final hs, final (by omega : a.length + b.length ≤ t)]
    have h := pref_nonneg f c (fun x hx => posit x (List.mem_append_right _ hx))
      (Nat.sub_le_sub_right st (a.length+b.length))
    omega

def ascent₁ := List.replicate 5 Letter.a ++ List.replicate 14 .b ++ List.replicate 19 .a
def descent := List.replicate 29 Letter.c
def ascent₂ := List.replicate 15 Letter.b ++ List.replicate 5 .a

theorem word_phases : word = ascent₁ ++ descent ++ ascent₂ := by rfl

private theorem up_steps (x y : Nat) (s : Step)
    (mem : s ∈ refine x y ascent₁ ++ refine x y ascent₂) : 0 ≤ dx s.1 ∧ 0 ≤ dy s.1 := by
  have any {w : List Letter} (good : ∀ letter ∈ w, letter = .a ∨ letter = .b) (h : s ∈ refine x y w) :
      0 ≤ dx s.1 ∧ 0 ≤ dy s.1 := by
    obtain ⟨letter,member,hletter⟩ := List.mem_flatMap.mp h
    rcases good letter member with rfl | rfl <;> simp [cell] at hletter <;>
      rcases hletter with ⟨_, rfl⟩ | rfl <;> decide
  rcases List.mem_append.mp mem with h | h
  · apply any _ h; intro letter ha; simp [ascent₁] at ha; grind
  · apply any _ h; intro letter ha; simp [ascent₂] at ha; grind

private theorem down_steps (x y : Nat) (s : Step) (mem : s ∈ refine x y descent) :
    dx s.1 ≤ 0 ∧ dy s.1 ≤ 0 := by
  obtain ⟨letter,ha,hs⟩ := List.mem_flatMap.mp mem
  have : letter = .c := by simpa [descent] using ha
  subst letter
  simp [cell] at hs
  rcases hs with rfl | ⟨_,rfl⟩ | rfl <;> decide

theorem coordinate_meet (x y : Nat) {i j k l : Nat}
    (ord : InOrder (refine x y word).length i j k l) :
    DiagonalsMeet (fine x y i).1 (fine x y j).1 (fine x y k).1 (fine x y l).1 ∧
    DiagonalsMeet (fine x y i).2 (fine x y j).2 (fine x y k).2 (fine x y l).2 := by
  have parts : refine x y word = refine x y ascent₁ ++ refine x y descent ++ refine x y ascent₂ := by
    rw [word_phases]; simp only [refine,List.flatMap_append]
  have closed := fine_closed x y
  simp only [fine, List.take_length, List.take_zero, total, Prod.mk.injEq,parts] at closed
  simp only [fine,parts] at ord ⊢
  exact ⟨phase_meet (fun s : Step => dx s.1) _ _ _ (fun s h => (up_steps x y s h).1)
    (fun s h => (down_steps x y s h).1) closed.1 ord,
    phase_meet (fun s : Step => dy s.1) _ _ _ (fun s h => (up_steps x y s h).2)
    (fun s h => (down_steps x y s h).2) closed.2 ord⟩

/-- All prefix counts lie between zero and 29, including the shared endpoints. -/
private theorem coarse_range {k : Nat} (hk : k ≤ 87) :
    -29 ≤ coarseX k ∧ coarseX k ≤ 29 ∧ -29 ≤ coarseY k ∧ coarseY k ≤ 29 := by
  have h := cuts_located ⟨k, by omega⟩
  change Located (atCut k) at h
  unfold coarseX coarseY Located at *
  omega

theorem coordinate_range (x y : Nat) {k : Nat} (hk : k ≤ (refine x y word).length) :
    -29*((x:Int)+1) ≤ (fine x y k).1 ∧ (fine x y k).1 ≤ 30*((x:Int)+1) ∧
    -29*((y:Int)+1) ≤ (fine x y k).2 ∧ (fine x y k).2 ≤ 30*((y:Int)+1) := by
  have cap := cut_mono x y hk
  rw [cut_last] at cap
  obtain ⟨ax,bx,ay,by'⟩ := coarse_range cap
  have muls (s : Nat) {c : Int} (a : -29 ≤ c) (b : c ≤ 29) :
      -29*((s:Int)+1) ≤ ((s:Int)+1)*c ∧ ((s:Int)+1)*c ≤ 29*((s:Int)+1) :=
    ⟨by rw [Int.mul_comm (-29)]; exact Int.mul_le_mul_of_nonneg_left a (by omega),
     by rw [Int.mul_comm 29]; exact Int.mul_le_mul_of_nonneg_left b (by omega)⟩
  have hx := muls x ax bx
  have hy := muls y ay by'
  have err := rounded_offset x y k
  dsimp only at err
  omega

theorem diameters (x y : Nat) {i j : Nat} (hi : i ≤ (refine x y word).length)
    (hj : j ≤ (refine x y word).length) :
    ((fine x y j).1-(fine x y i).1).natAbs ≤ 87*(x+1) ∧
    ((fine x y j).2-(fine x y i).2).natAbs ≤ 87*(y+1) := by
  have a := coordinate_range x y hi
  have b := coordinate_range x y hj
  rcases Int.natAbs_eq ((fine x y j).1-(fine x y i).1) with c | c <;>
    rcases Int.natAbs_eq ((fine x y j).2-(fine x y i).2) with d | d <;> omega

end TreeAdjoiningLanguages.ScaledWitness
