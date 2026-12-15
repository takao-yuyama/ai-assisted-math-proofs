import Marsh.GridTrace
import Marsh.MarkedNeutrality
import Marsh.GeometrySetup

/-!
# Circular tiles at an actual one-frame node

The complement of the node is one positively oriented tile on the lifted
circle. Every long first return supplies a separate ordinary tile. This
retains adjacent frontiers and distinguishes the two orientations at the cut.
-/
namespace Marsh.GridTiles

open Set Filter
open scoped Topology BigOperators
open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ConcreteSupports Marsh.ReturnRadial
open Marsh.MarkedGap Marsh.MarkedNeutrality Marsh.GrammarCutTree Marsh.GridTrace
open Marsh.TypedCompactness Marsh.EqualChordMass Marsh.GeometricInduction

universe u v w
variable {N : Type u} {F : Type v} {T : Type w} {G : Grammar N F T}

/-- The same two integer endpoints specify either a usual word factor or its
one-piece circular complement. The underlying sets used by the grammar live in ℕ. -/
inductive Zone where
  | factor (left right : ℕ)
  | exterior (left right : ℕ)
  deriving DecidableEq

namespace Zone

def positions : Zone → Set ℕ
  | .factor a b => Ico a b
  | .exterior a b => (Ico a b)ᶜ

noncomputable def ends (g : GridWord) : Zone → Endpoints
  | .factor a b => (g.time a,g.time b)
  | .exterior a b => (g.time b,g.time a+1)

def Bounded (M : ℕ) : Zone → Prop
  | .factor a b | .exterior a b => a ≤ b ∧ b ≤ M

/-- A nonempty node body makes the complementary interval have a definite orientation. -/
def CorePos : Zone → Prop
  | .factor a b | .exterior a b => a < b

theorem domain {g : GridWord} {z : Zone} (hz : z.Bounded g.size) :
    0 ≤ (z.ends g).1 ∧ (z.ends g).1 ≤ 1 ∧ (z.ends g).2 ≤ 2 ∧ 0 ≤ span (z.ends g) := by
  cases z with
  | factor a b | exterior a b =>
    obtain ⟨hab,hb⟩ := hz
    have h₁ := g.time_mem (hab.trans hb)
    have h₂ := g.time_mem hb
    have h₃ := g.time_monotone hab
    simp only [ends,span]
    constructor <;> try linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    exact ⟨by linarith [h₁.2,h₂.2],by linarith [h₁.2,h₂.2],by linarith [h₁.1,h₁.2,h₂.1,h₂.2]⟩

theorem separated_of_bounds {I J : Endpoints} (l : 0 ≤ I.1) (r : I.2 ≤ 1)
    (l' : 0 ≤ J.1) (r' : J.2 ≤ 1) (ord : I.2 ≤ J.1 ∨ J.2 ≤ I.1) :
    Separated shifts I J := by
  intro d hd
  simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact Or.inl (by linarith)
  · simpa using ord
  · exact Or.inr (by linarith)

theorem separated_exterior {g : GridWord} {a b c d : ℕ}
    (ord : a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ b ≤ g.size) :
    Separated shifts ((exterior a b).ends g) ((factor c d).ends g) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ord
  have ha := (g.time_mem (h₁.trans (h₂.trans (h₃.trans h₄)))).1
  have hd := (g.time_mem (h₃.trans h₄)).2
  have hac := g.time_monotone h₁
  have hdb := g.time_monotone h₃
  intro s hs
  simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> simp only [ends]
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inr (by linarith)

theorem separated_symm {I J : Endpoints} (h : Separated shifts I J) : Separated shifts J I := by
  intro d hd
  have hn : -d ∈ shifts := by
    simp only [shifts,Finset.mem_insert,Finset.mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl <;> norm_num
  rcases h (-d) hn with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

private theorem subset_bounds {a b c d : ℕ} (hpos : a < b) (h : Ico a b ⊆ Ico c d) :
    c ≤ a ∧ b ≤ d := by
  have hl := h (show a ∈ Ico a b from ⟨le_rfl,hpos⟩)
  have hr := h (show b-1 ∈ Ico a b from ⟨by omega,by omega⟩)
  exact ⟨hl.1, by have := hr.2; omega⟩

/-- Containment of the actual integer tile gives a single enclosing lifted
tile. Endpoints that touch the cut are included on both available lifts. -/
theorem contains_of_positions {g : GridWord} {z w : Zone}
    (hz : z.Bounded g.size) (hw : w.Bounded g.size) (hp : z.CorePos) (hp' : w.CorePos)
    (inc : z.positions ⊆ w.positions) : Contains shifts (z.ends g) (w.ends g) := by
  cases z with
  | factor a b =>
    cases w with
    | factor c d =>
      obtain ⟨hl,hr⟩ := subset_bounds hp inc
      exact ⟨0,zero_mem_shifts,by simpa [ends] using g.time_monotone hl,by simpa [ends] using g.time_monotone hr⟩
    | exterior c d =>
      have hdis : b ≤ c ∨ d ≤ a := by
        by_contra! bad
        have h : max a c ∈ Ico a b := ⟨le_max_left ..,max_lt hp bad.1⟩
        exact inc h ⟨le_max_right ..,max_lt bad.2 hp'⟩
      obtain ⟨hab,hb⟩ := hz
      obtain ⟨hcd,hd⟩ := hw
      rcases hdis with h | h
      · refine ⟨1,by simp [shifts],?_,?_⟩
        · dsimp [ends]; linarith [(g.time_mem hd).2,(g.time_mem (hab.trans hb)).1]
        · exact add_le_add (g.time_monotone h) le_rfl
      · refine ⟨0,zero_mem_shifts,by simpa [ends] using g.time_monotone h,?_⟩
        dsimp [ends]; linarith [(g.time_mem hb).2,(g.time_mem (hcd.trans hd)).1]
  | exterior a b =>
    cases w with
    | factor c d =>
      have h : max b d ∈ (Ico a b)ᶜ := fun x => (not_lt_of_ge (le_max_left ..)) x.2
      exact False.elim ((not_lt_of_ge (le_max_right ..)) (inc h).2)
    | exterior c d =>
      have h : Ico c d ⊆ Ico a b := compl_subset_compl.mp inc
      obtain ⟨hl,hr⟩ := subset_bounds hp' h
      exact ⟨0,zero_mem_shifts,by simpa [ends] using g.time_monotone hr,
        by simpa [ends] using add_le_add_right (g.time_monotone hl) 1⟩

end Zone

noncomputable def ordinary (j : Located G) := Zone.factor j.1 (j.1+j.2.word.length)
noncomputable def outside (p : Located G) := Zone.exterior p.1 (p.1+p.2.word.length)

def tag : Option (Located G) → Option N := Option.map (fun p => p.2.label)

noncomputable def zone (p : Located G) : Option (Located G) → Zone
  | none => outside p
  | some j => ordinary j

/-- A zero-sweep outside tile is omitted; ordinary slots always have positive length. -/
noncomputable def records (g : GridWord) (p : Located G) (h : ℕ) : Finset (Option (Located G)) := by
  classical
  let holes := ((pieces p).filter (fun j => h ≤ j.2.word.length)).toFinset.image some
  exact if p.2.word.length < g.size then insert none holes else holes

theorem mem_none {g : GridWord} {p : Located G} {h : ℕ} :
    none ∈ records g p h ↔ p.2.word.length < g.size := by
  classical
  unfold records
  split_ifs <;> simp_all

theorem mem_some {g : GridWord} {p j : Located G} {h : ℕ} :
    some j ∈ records g p h ↔ j ∈ pieces p ∧ h ≤ j.2.word.length := by
  classical
  unfold records
  split_ifs <;> simp

theorem zone_bounded {g : GridWord} {p : Located G} (bound : p.1+p.2.word.length ≤ g.size)
    {h k} (hk : k ∈ records g p h) : (zone p k).Bounded g.size := by
  cases k with
  | none => exact ⟨Nat.le_add_right ..,bound⟩
  | some j => exact ⟨Nat.le_add_right ..,(piece_inside (mem_some.mp hk).1).2.1.trans bound⟩

theorem zone_core {g : GridWord} {p : Located G} (positive : 0 < p.2.word.length)
    {h k} (hk : k ∈ records g p h) : (zone p k).CorePos := by
  cases k with
  | none => exact Nat.lt_add_of_pos_right positive
  | some j => exact Nat.lt_add_of_pos_right (piece_inside (mem_some.mp hk).1).2.2

theorem zone_span_pos {g : GridWord} {p : Located G} {h k} (hk : k ∈ records g p h) :
    0 < span ((zone p k).ends g) := by
  cases k with
  | none =>
    have hlt : (p.2.word.length:ℝ) / g.size < 1 :=
      (div_lt_one g.size_pos).mpr (Nat.cast_lt.mpr (mem_none.mp hk))
    simp only [zone,outside,Zone.ends,span,GridWord.time,Nat.cast_add,add_div]; linarith
  | some j => exact sub_pos.mpr (g.time_strict (Nat.lt_add_of_pos_right (piece_inside (mem_some.mp hk).1).2.2))

theorem zone_separated {g : GridWord} {p : Located G} (bound : p.1+p.2.word.length ≤ g.size)
    {h k l} (hk : k ∈ records g p h) (hl : l ∈ records g p h) (hne : k ≠ l) :
    Separated shifts ((zone p k).ends g) ((zone p l).ends g) := by
  have ext {j : Located G} (hj : some j ∈ records g p h) :
      Separated shifts ((outside p).ends g) ((ordinary j).ends g) := by
    obtain ⟨a,b,_⟩ := piece_inside (mem_some.mp hj).1
    exact Zone.separated_exterior ⟨a,Nat.le_add_right ..,b,bound⟩
  cases k with
  | none =>
    cases l with
    | none => contradiction
    | some j => exact ext hl
  | some j =>
    cases l with
    | none => exact Zone.separated_symm (ext hk)
    | some m =>
      have hj := (mem_some.mp hk).1
      have hm := (mem_some.mp hl).1
      have hd := slot_disjoint hj hm (fun eq => hne (congrArg some eq))
      have ord : j.1+j.2.word.length ≤ m.1 ∨ m.1+m.2.word.length ≤ j.1 := by
        by_contra! bad
        have hp := (piece_inside hj).2.2
        have hq := (piece_inside hm).2.2
        exact Set.disjoint_left.mp hd (show max j.1 m.1 ∈ body j from ⟨le_max_left ..,max_lt (by omega) bad.1⟩)
          (show max j.1 m.1 ∈ body m from ⟨le_max_right ..,max_lt bad.2 (by omega)⟩)
      have ebj := (piece_inside hj).2.1.trans bound
      have ebm := (piece_inside hm).2.1.trans bound
      apply Zone.separated_of_bounds
      exact (g.time_mem (Nat.le_add_right .. |>.trans ebj)).1
      exact (g.time_mem ebj).2
      exact (g.time_mem (Nat.le_add_right .. |>.trans ebm)).1
      exact (g.time_mem ebm).2
      exact ord.imp (fun he => g.time_monotone he) (fun he => g.time_monotone he)


abbrev typeCount (N : Type*) [Fintype N] := Fintype.card (Option N)

noncomputable def code [Fintype N] (k : Option (Located G)) : Fin (typeCount N) :=
  Fintype.equivFin _ (tag k)

noncomputable def group [Fintype N] (g : GridWord) (p : Located G) (h : ℕ)
    (i : Fin (typeCount N)) : Finset (Option (Located G)) := by
  classical
  exact (records g p h).filter (code · = i)

theorem in_group [Fintype N] {g : GridWord} {p : Located G} {h : ℕ} {i : Fin (typeCount N)} {k} :
    k ∈ group g p h i ↔ k ∈ records g p h ∧ code k = i := by classical simp [group]

noncomputable def arc (g : GridWord) (p : Located G) (k : Option (Located G)) : Endpoints := (zone p k).ends g

theorem arc_injective {g : GridWord} {p : Located G} (bound : p.1+p.2.word.length ≤ g.size) {h : ℕ} :
    Set.InjOn (arc g p) (records g p h) := by
  intro k hk l hl heq
  by_contra neq
  have hs := zone_separated bound hk hl neq 0 zero_mem_shifts
  have hp := zone_span_pos hk
  change (arc g p k).2+0 ≤ (arc g p l).1 ∨ (arc g p l).2 ≤ (arc g p k).1+0 at hs
  change 0 < (arc g p k).2-(arc g p k).1 at hp
  rw [← heq] at hs
  rcases hs with hh | hh <;> linarith

noncomputable def row [Fintype N] (g : GridWord) (p : Located G) (bound : p.1+p.2.word.length ≤ g.size)
    (h : ℕ) (i : Fin (typeCount N)) : Packing 2 where
  tiles := (group g p h i).image (arc g p)
  positive := by
    rintro _ hI
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hI
    exact sub_pos.mp (zone_span_pos (in_group.mp hk).1)
  within := by
    rintro _ hI
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hI
    have hh := Zone.domain (zone_bounded bound (in_group.mp hk).1)
    exact ⟨hh.1,hh.2.2.1⟩
  disjoint := by
    rintro I hI J hJ ne
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hJ
    have hh := zone_separated bound (in_group.mp hk).1 (in_group.mp hl).1
      (fun eq => ne (congrArg (arc g p) eq)) 0 zero_mem_shifts
    apply Set.disjoint_left.mpr
    intro x hx hy
    change (arc g p k).2+0 ≤ (arc g p l).1 ∨ (arc g p l).2 ≤ (arc g p k).1+0 at hh
    rcases hh with hh | hh <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem mem_row [Fintype N] {g : GridWord} {p : Located G} {bound : p.1+p.2.word.length ≤ g.size}
    {h i I} : I ∈ (row g p bound h i).tiles ↔
      ∃ k ∈ records g p h, code k = i ∧ arc g p k = I := by
  classical
  simp [row,group, and_assoc]

theorem sum_rows [Fintype N] {g : GridWord} {p : Located G} (bound : p.1+p.2.word.length ≤ g.size)
    (h : ℕ) {V : Type*} [AddCommMonoid V] (f : Endpoints → V) :
    ∑ i, ∑ I ∈ (row g p bound h i).tiles, f I = ∑ k ∈ records g p h, f (arc g p k) := by
  classical
  calc
    _ = ∑ i, ∑ k ∈ group g p h i, f (arc g p k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_image
      exact fun k hk l hl => arc_injective bound (in_group.mp hk).1 (in_group.mp hl).1
    _ = _ := Finset.sum_fiberwise_of_maps_to (s := records g p h) (t := Finset.univ)
      (g := code) (fun _ _ => Finset.mem_univ _) _

private theorem long_nodup (p : Located G) (h : ℕ) :
    (longSlots (p.2.tree.frontier 1) p.1 h).Nodup := by
  have hp := (slots_ordered (p.2.tree.frontier 1) p.1).filter (fun j => decide (h ≤ j.2.word.length))
  apply hp.imp_of_mem
  intro j m hj _ hle heq
  subst m
  have ht := (piece_inside (p := p) (List.mem_filter.mp hj).1).2.2
  omega

theorem sum_records {g : GridWord} {p : Located G} (h : ℕ) {V : Type*} [AddCommMonoid V]
    (f : Option (Located G) → V) (absent : g.size ≤ p.2.word.length → f none = 0) :
    ∑ k ∈ records g p h, f k = f none + ((longSlots (p.2.tree.frontier 1) p.1 h).map (fun j => f (some j))).sum := by
  classical
  let holes := longSlots (p.2.tree.frontier 1) p.1 h
  have he : ∑ k ∈ holes.toFinset.image some, f k = (holes.map (fun j => f (some j))).sum := by
    rw [Finset.sum_image (fun _ _ _ _ => Option.some.inj)]
    exact List.sum_toFinset _ (long_nodup p h)
  change (∑ k ∈ (if p.2.word.length < g.size then insert none (holes.toFinset.image some) else holes.toFinset.image some), f k) = _
  split_ifs with hl
  · rw [Finset.sum_insert (by simp),he]
  · rw [he,absent (le_of_not_gt hl),zero_add]

theorem overflow_zero {g : GridWord} {p : Located G} (bound : p.1+p.2.word.length ≤ g.size)
    (absent : g.size ≤ p.2.word.length) : arc g p none = (1,1) := by
  have h₀ : p.1 = 0 := by omega
  have hN : p.2.word.length = g.size := by omega
  simp [arc,zone,outside,Zone.ends,h₀,hN,time_zero,time_size]

theorem records_mass {g : GridWord} {p : Located G} (bound : p.1+p.2.word.length ≤ g.size) (h : ℕ) :
    ∑ k ∈ records g p h, span (arc g p k) = 1 - ((supportFinset p h).card : ℝ)/g.size := by
  rw [sum_records h (fun k => span (arc g p k)) (fun he => by rw [overflow_zero bound he]; simp [span])]
  let holes := longSlots (p.2.tree.frontier 1) p.1 h
  have ordinary_span (j : Located G) : span (arc g p (some j)) = (j.2.word.length:ℝ)/g.size := by
    simp [span,arc,zone,ordinary,Zone.ends,GridWord.time,add_div]
  have outside_span : span (arc g p none) = 1-(p.2.word.length:ℝ)/g.size := by
    simp [span,arc,zone,outside,Zone.ends,GridWord.time,add_div]
  have base := support_partition p h (fun _ => (1:ℝ)/g.size)
  have ev (j : Located G) : ∑ _i ∈ Finset.Ico j.1 (j.1+j.2.word.length), (1:ℝ)/g.size =
      (j.2.word.length:ℝ)/g.size := by simp [nsmul_eq_mul,div_eq_mul_inv]
  simp_rw [ev] at base
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div] at base
  simp only [outside_span,ordinary_span]
  linarith


/-- Nesting remembers the tile of each occurrence. An outside tile of zero
circular length cannot receive an earlier positive tile. -/
theorem records_nested {g : GridWord} {p q : Located G} {h : ℕ}
    (bp : p.1+p.2.word.length ≤ g.size) (bq : q.1+q.2.word.length ≤ g.size)
    (pp : 0 < p.2.word.length) (pq : 0 < q.2.word.length)
    (ancestor : ∀ I, IsRemovedTile p h I → ∃ J, IsRemovedTile q h J ∧ I ⊆ J)
    {k : Option (Located G)} (hk : k ∈ records g p h) :
    ∃ l ∈ records g q h, Contains shifts (arc g p k) (arc g q l) := by
  have old : IsRemovedTile p h (zone p k).positions := by
    cases k with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j,(mem_some.mp hk).1,(mem_some.mp hk).2,rfl⟩
  obtain ⟨J,hJ,inc⟩ := ancestor _ old
  rcases hJ with rfl | ⟨j,hj,hl,rfl⟩
  · have contain := Zone.contains_of_positions (zone_bounded bp hk)
      (show (outside q).Bounded g.size from ⟨Nat.le_add_right ..,bq⟩)
      (zone_core pp hk) (show (outside q).CorePos from Nat.lt_add_of_pos_right pq) inc
    refine ⟨none,mem_none.mpr ?_,contain⟩
    by_contra! hzero
    have ht := contain.span_le
    change span (arc g p k) ≤ span (arc g q none) at ht
    rw [overflow_zero bq hzero] at ht
    have hpos : 0 < span (arc g p k) := zone_span_pos hk
    simpa [span] using (lt_of_lt_of_le hpos ht)
  · have hm : some j ∈ records g q h := mem_some.mpr ⟨hj,hl⟩
    exact ⟨some j,hm,Zone.contains_of_positions (zone_bounded bp hk) (zone_bounded bq hm)
      (zone_core pp hk) (zone_core pq hm) inc⟩

section Occurrence

variable {start : N} {initial : List F} {g : GridWord} {letter : T → Plane}
    (O : Marsh.MarkedGap.Occurrence G start initial g letter)

def here : Located G := located O.left.length O.tree

theorem outer_bound : (here O).1+(here O).2.word.length ≤ g.size :=
  (O.read.factor O.left O.word O.right rfl).1

theorem ordinary_chord (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0)
    {j : Located G} (hj : j ∈ pieces (here O)) :
    chord (trace g B α) (arc g (here O) (some j)) = (α*g.size)⁻¹ • displacement letter j.2.word := by
  obtain ⟨_,bound,hword⟩ := O.slot_reads (p := j.2) (j := j.1) hj
  rw [← hword]
  exact trace_chord B closed ⟨(Nat.le_add_right ..).trans bound, Or.inl rfl⟩ ⟨bound,Or.inl rfl⟩

theorem exterior_chord (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0) :
    chord (trace g B α) (arc g (here O) none) = -((α*g.size)⁻¹ • displacement letter O.word) := by
  have h := O.read.factor O.left O.word O.right rfl
  rw [← h.2, ← smul_neg, neg_sub]
  exact trace_chord B closed ⟨h.1,Or.inl rfl⟩
    ⟨(Nat.le_add_right ..).trans h.1,Or.inr rfl⟩

theorem same_chord (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    {h : ℕ} {k l : Option (Located G)} (hk : k ∈ records g (here O) h) (hl : l ∈ records g (here O) h)
    (same : tag k = tag l) :
    chord (trace g B α) (arc g (here O) k) = chord (trace g B α) (arc g (here O) l) := by
  cases k with
  | none => cases l with
    | none => rfl
    | some m => contradiction
  | some j => cases l with
    | none => contradiction
    | some m =>
      have hj := (mem_some.mp hk).1
      have hm := (mem_some.mp hl).1
      rw [ordinary_chord O B α closed hj, ordinary_chord O B α closed hm]
      obtain ⟨_,_,_,_,hslot,_⟩ := slot_factor (j := j.1) (p := j.2) hj
      obtain ⟨_,_,_,_,mslot,_⟩ := slot_factor (j := m.1) (p := m.2) hm
      exact congrArg _ (O.tree.same_return_displacement letter O.outside sound hslot mslot (Option.some.inj same))

private theorem sum_scaled {ι : Type*} (s : ℝ) (l : List ι) (f : ι → Plane) :
    (l.map (fun i => s • f i)).sum = s • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,smul_add]

theorem records_chord (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0) (h : ℕ) :
    ∑ k ∈ records g (here O) h, chord (trace g B α) (arc g (here O) k) =
      -((α*g.size)⁻¹ • displacement letter (O.residual h)) := by
  rw [sum_records h (fun k => chord (trace g B α) (arc g (here O) k))
    (fun he => by rw [overflow_zero (outer_bound O) he]; simp [chord]), exterior_chord O B α closed]
  let holes := longSlots (O.tree.frontier 1) O.left.length h
  have he : (holes.map (fun j => chord (trace g B α) (arc g (here O) (some j)))).sum =
      (α*g.size)⁻¹ • (holes.map (fun j => displacement letter j.2.word)).sum := by
    rw [← sum_scaled]
    refine congrArg List.sum (List.map_congr_left (fun j hj => ?_))
    exact ordinary_chord O B α closed (List.mem_filter.mp hj).1
  change -_ + (holes.map _).sum = _
  rw [he]
  have hid := mask_plus_long (O.tree.frontier 1) O.left.length h letter
  rw [O.tree.spells] at hid
  change displacement letter (O.residual h)+(holes.map (fun j => displacement letter j.2.word)).sum = displacement letter O.word at hid
  rw [← hid,smul_add]
  abel

noncomputable def value [Fintype N] (B : ℝ → Plane) (α : ℝ) (h : ℕ) (i : Fin (typeCount N)) : Plane := by
  classical
  exact if ne : (group g (here O) h i).Nonempty then chord (trace g B α) (arc g (here O) ne.choose) else 0

theorem common_value [Fintype N] (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0) {h i I}
    (hI : I ∈ (row g (here O) (outer_bound O) h i).tiles) :
    chord (trace g B α) I = value O B α h i := by
  classical
  obtain ⟨k,hk,hcode,rfl⟩ := mem_row.mp hI
  have ne : (group g (here O) h i).Nonempty := ⟨k,in_group.mpr ⟨hk,hcode⟩⟩
  simp only [value,dite_eq_left ne]
  have hother := in_group.mp ne.choose_spec
  exact same_chord O B α closed sound hk hother.1 ((Fintype.equivFin _).injective (hcode.trans hother.2.symm))

noncomputable def loss (h : ℕ) := 1-((supportFinset (here O) h).card:ℝ)/g.size

/-- The exact compactness-input configuration for this occurrence. -/
noncomputable def configuration [Fintype N] (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0) (h : ℕ) (small : loss O h ≤ 1/2) :
    Configuration (typeCount N) shifts (trace g B α) (loss O h) (-((α*g.size)⁻¹ • displacement letter (O.residual h))) where
  row := row g (here O) (outer_bound O) h
  value := value O B α h
  start := by
    intro i I hI
    obtain ⟨k,hk,_,rfl⟩ := mem_row.mp hI
    exact (Zone.domain (zone_bounded (outer_bound O) hk)).2.1
  short := by
    intro i I hI
    obtain ⟨k,hk,_,rfl⟩ := mem_row.mp hI
    have hs := Finset.single_le_sum (f := fun k => span (arc g (here O) k))
      (fun k hk => (zone_span_pos hk).le) hk
    rw [records_mass (outer_bound O)] at hs
    exact hs.trans small
  common := fun _ _ hi => common_value O B α closed sound hi
  disjoint := by
    intro i j I J hI hJ diff
    obtain ⟨k,hk,rfl,rfl⟩ := mem_row.mp hI
    obtain ⟨l,hl,rfl,rfl⟩ := mem_row.mp hJ
    apply zone_separated (outer_bound O) hk hl
    rintro rfl
    simp at diff
  mass := (sum_rows (outer_bound O) h span).trans (records_mass (outer_bound O) h)
  neutral := (sum_rows (outer_bound O) h (chord (trace g B α))).trans (records_chord O B α closed h)


theorem row_cost [Fintype N] (B : ℝ → Plane) {α : ℝ} (hα : 0 < α) (closed : g.point g.size = g.point 0)
    {h i I} (hI : I ∈ (row g (here O) (outer_bound O) h i).tiles) :
    ‖chord (trace g B α) I‖ ≤ α⁻¹*span I := by
  obtain ⟨k,hk,_,rfl⟩ := mem_row.mp hI
  cases k with
  | none =>
    have hb := O.read.factor O.left O.word O.right rfl
    rw [exterior_chord O B α closed,norm_neg, ← hb.2]
    have he : ‖(α*g.size)⁻¹ • (g.point (O.left.length+O.word.length)-g.point O.left.length)‖ =
        ‖(α*g.size)⁻¹ • (g.point O.left.length-g.point (O.left.length+O.word.length))‖ := by
      rw [← neg_sub (g.point (O.left.length+O.word.length)) (g.point O.left.length),smul_neg,norm_neg]
    rw [he]
    exact wrap_cost g hα closed (Nat.le_add_right ..) hb.1
  | some j =>
    have hj := (mem_some.mp hk).1
    have hw := O.slot_reads (p := j.2) (j := j.1) hj
    rw [ordinary_chord O B α closed hj, ← hw.2.2]
    exact forward_cost g hα (Nat.le_add_right ..) hw.2.1

theorem row_width [Fintype N] (h : ℕ) (i : Fin (typeCount N)) :
    (row g (here O) (outer_bound O) h i).tiles.card ≤ 1 ∨
      ∀ I ∈ (row g (here O) (outer_bound O) h i).tiles, ((max h 1 : ℕ):ℝ)/g.size ≤ span I := by
  classical
  by_cases htype : i = code (G := G) none
  · left
    apply Finset.card_le_one.mpr
    intro I hi J hj
    obtain ⟨k,_,hki,rfl⟩ := mem_row.mp hi
    obtain ⟨l,_,hli,rfl⟩ := mem_row.mp hj
    have onlyNone (x : Option (Located G)) (hx : code x = i) : x = none := by
      have he : tag x = none := (Fintype.equivFin _).injective (hx.trans htype)
      cases x with
      | none => rfl
      | some j => contradiction
    rw [onlyNone k hki,onlyNone l hli]
  · right
    intro I hI
    obtain ⟨k,hk,hki,rfl⟩ := mem_row.mp hI
    cases k with
    | none => exact (htype hki.symm).elim
    | some j =>
      obtain ⟨hj,hl⟩ := mem_some.mp hk
      have hp := (piece_inside hj).2.2
      have hbig : max h 1 ≤ j.2.word.length := max_le hl hp
      simpa [span,arc,zone,ordinary,Zone.ends,GridWord.time,add_div] using
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hbig : (max h 1 : ℕ) ≤ (j.2.word.length:ℝ)) g.size_pos.le

theorem loss_eq_node {word : List T} {d : Tree G start [] word} (hw : 0 < word.length)
    (read : Reads g letter word) (i : Vertex d) (at_node : here O = pos d i) (h : ℕ) :
    loss O h = (concreteTree d hw h).loss i := by
  have right := outer_bound O
  have he : kept word.length (support (pos d i) h) = supportFinset (here O) h := by
    ext k
    rw [← at_node,mem_supportFinset]
    simp only [kept,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hk => ⟨read.length ▸ (hk.1.2.trans_le right),hk⟩⟩
  change _ = 1 - ((kept word.length (support (pos d i) h)).card:ℝ)/word.length
  rw [he,read.length]
  rfl

theorem body_positive_of_near (h : ℕ) (near : loss O h ≤ 1/2) : 0 < (here O).2.word.length := by
  by_contra! hzero
  have hz := Nat.eq_zero_of_le_zero hzero
  have he : supportFinset (here O) h = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hl,hr⟩ := (mem_supportFinset.mp hk).1
    rw [hz,Nat.add_zero] at hr
    exact hr.not_ge hl
  simp [loss,he] at near
  linarith

theorem nested_configurations [Fintype N] (O' : Marsh.MarkedGap.Occurrence G start initial g letter)
    (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    (h : ℕ) (hs : loss O h ≤ 1/2) (ht : loss O' h ≤ 1/2)
    (ancestor : ∀ I, IsRemovedTile (here O) h I → ∃ J, IsRemovedTile (here O') h J ∧ I ⊆ J) :
    Nested (configuration O B α closed sound h hs) (configuration O' B α closed sound h ht) := by
  intro i I hI
  obtain ⟨k,hk,_,rfl⟩ := (mem_row (bound := outer_bound O)).mp hI
  obtain ⟨l,hl,inc⟩ := records_nested (outer_bound O) (outer_bound O') (body_positive_of_near O h hs)
    (body_positive_of_near O' h ht) ancestor hk
  exact ⟨code l, arc g (here O') l, (mem_row (bound := outer_bound O')).mpr ⟨l,hl,rfl,rfl⟩,inc⟩

end Occurrence

#print axioms Zone.contains_of_positions
#print axioms records_mass
#print axioms records_chord
#print axioms configuration
#print axioms row_width
#print axioms nested_configurations

end Marsh.GridTiles
