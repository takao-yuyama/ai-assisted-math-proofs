import KSPositions
import GrammarDifferences

namespace TreeAdjoiningLanguages.GridProjection

open TreeAdjoiningLanguages.KSObstruction MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences

/-- A single coarse step changes at most one of the three letter counts. -/
theorem prefix_counts {p q : Position} (hp : Located p) (hq : Located q)
    (ordered : p.idx ≤ q.idx) :
    p.a ≤ q.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c ∧
    (q.a-p.a) + (q.b-p.b) + (q.c-p.c) = q.idx-p.idx := by
  unfold Located at hp hq
  omega

theorem two_short_intervals {i j k l : Position}
    (hi : Located i) (hj : Located j) (hk : Located k) (hl : Located l)
    (ij : i.idx ≤ j.idx) (kl : k.idx ≤ l.idx)
    (first : j.idx ≤ i.idx + 1) (second : l.idx ≤ k.idx + 1) : Leaf i j k l := by
  have one := prefix_counts hi hj ij
  have two := prefix_counts hk hl kl
  simp only [Leaf, amount]
  omega

variable {N T : Type} {h : HeadRules N T} {start : N}

/-- A single monotone map on cut positions is used for the entire derivation. -/
structure Coarsening (length : Nat) where
  cut : Nat → Nat
  first : cut 0 = 0
  last : cut length = 87
  mono : ∀ {i j}, i ≤ j → cut i ≤ cut j
  oneStep : ∀ n, n < length → cut (n + 1) ≤ cut n + 1

def point {n : Nat} (f : Coarsening n) (j : Nat) := atCut (f.cut j)

theorem point_located {n : Nat} (f : Coarsening n) {j : Nat} (hj : j ≤ n) :
    Located (point f j) := by
  have := f.mono hj
  rw [f.last] at this
  exact cuts_located ⟨f.cut j, Nat.lt_succ_of_le this⟩

/-- The central-grid argument supplies only the two signed inequalities at each
actual occurrence. Monotonicity, terminal size and all nodes of the tree are derived below. -/
def LocalBalance (w : Word T) (f : Coarsening w.length) (h : HeadRules N T) (start : N) : Prop :=
  ∀ {A p t r u v}, Context h start A p t r → Head h A u v →
    p ++ u ++ t ++ v ++ r = w →
    Balanced (point f p.length) (point f (p.length + u.length))
      (point f (p.length + u.length + t.length))
      (point f (p.length + u.length + t.length + v.length))

private theorem conditions {w : Word T} {f : Coarsening w.length}
    (balance : LocalBalance w f h start) {A p t r u v} (ctx : Context h start A p t r)
    (d : Head h A u v) (hw : p ++ u ++ t ++ v ++ r = w) :
    NodeConditions (point f p.length) (point f (p.length + u.length))
      (point f (p.length + u.length + t.length))
      (point f (p.length + u.length + t.length + v.length)) := by
  have cap := congrArg List.length hw
  simp only [List.length_append] at cap
  refine ⟨point_located f (by omega), point_located f (by omega),
    point_located f (by omega), point_located f (by omega), ?_, balance ctx d hw⟩
  simp only [Ordered, point, atCut, Int.ofNat_le]
  exact ⟨f.mono (by omega), f.mono (by omega), f.mono (by omega)⟩

private theorem short_cut {n : Nat} (f : Coarsening n) (j e : Nat) (small : e ≤ 1)
    (cap : j + e ≤ n) : f.cut (j + e) ≤ f.cut j + 1 := by
  by_cases empty : e = 0
  · subst e; simp
  · have one : e = 1 := by omega
    subst e
    exact f.oneStep j (by omega)

theorem to_decomp {w : Word T} {f : Coarsening w.length} (balance : LocalBalance w f h start)
    {A u v} (d : Head h A u v) {p t r} (ctx : Context h start A p t r)
    (hw : p ++ u ++ t ++ v ++ r = w) :
    Decomp (point f p.length) (point f (p.length + u.length))
      (point f (p.length + u.length + t.length))
      (point f (p.length + u.length + t.length + v.length)) := by
  induction d generalizing p t r with
  | @terminal A a b rule =>
    have cond := conditions balance ctx (.terminal rule) hw
    apply Decomp.leaf cond
    have cap := congrArg List.length hw
    simp only [List.length_append] at cap
    have la : a.toList.length ≤ 1 := by cases a <;> simp
    have lb : b.toList.length ≤ 1 := by cases b <;> simp
    have h1 := short_cut f p.length a.toList.length la (by omega)
    have h2 := short_cut f (p.length + a.toList.length + t.length) b.toList.length lb (by omega)
    apply two_short_intervals cond.first cond.second cond.third cond.fourth
      cond.ordered.1 cond.ordered.2.2
    · simp only [point, atCut]; omega
    · simp only [point, atCut]; omega
  | left rule b c ib ic =>
    have cond := conditions balance ctx (.left rule b c) hw
    have x := ib (.leftB ctx rule c) (by simpa only [List.append_assoc, List.nil_append] using hw)
    have y := ic (.leftC ctx rule b) (by simpa only [List.append_assoc] using hw)
    simp only [List.length_append, List.length_nil, Nat.add_zero, Nat.add_assoc] at x y cond ⊢
    exact .left cond x y
  | right rule b c ib ic =>
    have cond := conditions balance ctx (.right rule b c) hw
    have x := ib (.rightB ctx rule c) (by simpa only [List.append_assoc] using hw)
    have y := ic (.rightC ctx rule b) (by simpa only [List.append_assoc, List.nil_append] using hw)
    simp only [List.length_append, List.length_nil, Nat.add_zero, Nat.add_assoc] at x y cond ⊢
    exact .right cond x y
  | wrap rule b c ib ic =>
    have cond := conditions balance ctx (.wrap rule b c) hw
    have x := ib (.wrapB ctx rule c) (by simpa only [List.append_assoc] using hw)
    have y := ic (.wrapC ctx rule b) (by simpa only [List.append_assoc] using hw)
    simp only [List.length_append, Nat.add_assoc] at x y cond ⊢
    exact .wrap cond x y

theorem root_projects {w : Word T} {f : Coarsening w.length} (balance : LocalBalance w f h start)
    {u v} (d : Head h start u v) (hw : u ++ v = w) :
    ∃ j, Decomp (atCut 0) j j (atCut 87) := by
  have total := congrArg List.length hw
  have full : [] ++ u ++ [] ++ v ++ [] = w := by simpa using hw
  have result := to_decomp balance d (.root : Context h start start [] [] []) full
  simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at result
  simp only [List.length_append] at total
  simpa only [point, total, f.first, f.last] using
    (show ∃ j, Decomp (point f 0) j j (point f (u.length + v.length))
       from ⟨_, result⟩)

end TreeAdjoiningLanguages.GridProjection

