import GroupComparisons

/-! Cyclic commensurators, their transport, and the right cosets used in the
two components of a head rule. We use the same explicit group laws as the
comparison lemma. -/

namespace MullerSchupp.ParentCosets

open MullerSchupp.GroupComparisons (GroupLaw)

variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv

attribute [local simp] GroupLaw.one_mul GroupLaw.mul_one GroupLaw.mul_inv GroupLaw.inv_mul

@[local simp] private theorem inv_mul_cancel_left (a b : G) : ι a ⋆ (a ⋆ b) = b := by
  rw [← GroupLaw.assoc, GroupLaw.inv_mul, GroupLaw.one_mul]

@[local simp] private theorem mul_inv_cancel_left (a b : G) : a ⋆ (ι a ⋆ b) = b := by
  rw [← GroupLaw.assoc, GroupLaw.mul_inv, GroupLaw.one_mul]

private theorem unique_right_inv {a b : G} (h : a ⋆ b = 𝟙) : b = ι a := by
  calc b = ι a ⋆ (a ⋆ b) := (inv_mul_cancel_left a b).symm
       _ = ι a := by simp [h]

@[local simp] private theorem mul_inv_rev (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  apply Eq.symm
  apply unique_right_inv
  simp [GroupLaw.assoc]

@[local simp] private theorem inv_inv (a : G) : ι (ι a) = a :=
  (unique_right_inv (GroupLaw.inv_mul a)).symm

@[local simp] private theorem inv_one : ι (𝟙 : G) = 𝟙 :=
  (unique_right_inv (GroupLaw.one_mul (𝟙 : G))).symm

def conj (g x : G) := g ⋆ x ⋆ ι g

@[local simp] theorem conj_one (g : G) : conj g 𝟙 = 𝟙 := by simp [conj]
@[local simp] theorem one_conj (x : G) : conj 𝟙 x = x := by simp [conj]
@[local simp] theorem conj_self (x : G) : conj x x = x := by simp [conj, GroupLaw.assoc]
theorem conj_comp (g h x : G) : conj (g ⋆ h) x = conj g (conj h x) := by
  simp [conj, GroupLaw.assoc]
theorem conj_mul (g x y : G) : conj g (x ⋆ y) = conj g x ⋆ conj g y := by
  simp [conj, GroupLaw.assoc]
@[local simp] theorem conj_inv (g x : G) : conj g (ι x) = ι (conj g x) := by
  simp [conj, GroupLaw.assoc]

def pow (x : G) : Nat → G
  | 0 => 𝟙
  | n + 1 => pow x n ⋆ x

@[local simp] theorem pow_one (x : G) : pow x 1 = x := by simp [pow]
theorem pow_commutes (x : G) (n : Nat) : x ⋆ pow x n = pow x n ⋆ x := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, ← GroupLaw.assoc, ih]
theorem pow_add (x : G) (m n : Nat) : pow x (m + n) = pow x m ⋆ pow x n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.add_succ, pow, ih, pow, GroupLaw.assoc]

theorem pow_mul (x : G) (m n : Nat) : pow (pow x m) n = pow x (m * n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, ih, Nat.mul_succ, pow_add]

@[local simp] theorem pow_inv (x : G) (n : Nat) : pow (ι x) n = ι (pow x n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, pow, ← pow_commutes x n, mul_inv_rev, ih]

@[local simp] theorem conj_pow (g x : G) (n : Nat) : conj g (pow x n) = pow (conj g x) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, conj_mul, ih, pow]

def UpToInv (x y : G) : Prop := x = y ∨ x = ι y
def Related (x y : G) : Prop := ∃ m n : Nat, 0 < m ∧ 0 < n ∧ UpToInv (pow x m) (pow y n)
def InfiniteOrder (x : G) : Prop := ∀ n : Nat, 0 < n → pow x n ≠ 𝟙

private theorem upToInv_symm {x y : G} (h : UpToInv x y) : UpToInv y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simp [h])

private theorem upToInv_trans {x y z : G} (h : UpToInv x y) (k : UpToInv y z) : UpToInv x z := by
  rcases h with rfl | h
  · exact k
  · rcases k with rfl | k
    · exact Or.inr h
    · exact Or.inl (by simp [h, k])

private theorem upToInv_pow {x y : G} (h : UpToInv x y) (n : Nat) : UpToInv (pow x n) (pow y n) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by simp [h])

theorem related_refl (x : G) : Related x x := ⟨1, 1, by decide, by decide, Or.inl rfl⟩
theorem related_symm {x y : G} (h : Related x y) : Related y x := by
  obtain ⟨m, n, hm, hn, h⟩ := h
  exact ⟨n, m, hn, hm, upToInv_symm h⟩

theorem related_trans {x y z : G} (h : Related x y) (k : Related y z) : Related x z := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨c, d, hc, hd, k⟩ := k
  refine ⟨a * c, d * b, Nat.mul_pos ha hc, Nat.mul_pos hd hb, ?_⟩
  have first := upToInv_pow h c
  have second := upToInv_pow k b
  simp only [pow_mul] at first second
  rw [Nat.mul_comm c b] at second
  exact upToInv_trans first second

theorem related_conj (g : G) {x y : G} (rel : Related x y) : Related (conj g x) (conj g y) := by
  obtain ⟨m, n, hm, hn, eq | eq⟩ := rel
  · exact ⟨m, n, hm, hn, Or.inl (by simpa using congrArg (conj g) eq)⟩
  · exact ⟨m, n, hm, hn, Or.inr (by simpa using congrArg (conj g) eq)⟩

theorem infinite_conj (g : G) {x : G} (inf : InfiniteOrder x) : InfiniteOrder (conj g x) := by
  intro n hn eq
  rw [← conj_pow] at eq
  have original := congrArg (conj (ι g)) eq
  exact inf n hn (by simpa only [← conj_comp, GroupLaw.inv_mul, one_conj, conj_one] using original)

/-- For infinite-order a, this is the commensurator of its cyclic subgroup. -/
def E (a g : G) : Prop := Related a (conj g a)

structure Subgroup (G : Type) [GroupLaw G] where
  mem : G → Prop
  one : mem 𝟙
  mul : ∀ {x y}, mem x → mem y → mem (x ⋆ y)
  inv : ∀ {x}, mem x → mem (ι x)

def commensurator (a : G) : Subgroup G where
  mem := E a
  one := by simpa [E] using related_refl a
  mul {x y} hx hy := by
    change Related a (conj (x ⋆ y) a)
    rw [conj_comp]
    exact related_trans hx (related_conj x hy)
  inv {x} hx := by
    have h := related_conj (ι x) (related_symm hx)
    simpa only [E, ← conj_comp, GroupLaw.inv_mul, one_conj] using h

theorem e_refl (a : G) : E a a := by simpa [E] using related_refl a

theorem e_iff_of_related {a b : G} (line : Related a b) (x : G) : E a x ↔ E b x := by
  constructor
  · intro h
    exact related_trans (related_symm line) (related_trans h (related_conj x line))
  · intro h
    exact related_trans line (related_trans h (related_conj x (related_symm line)))

theorem e_conj_iff (g a x : G) : E (conj g a) (conj g x) ↔ E a x := by
  have transport {x y z : G} (rel : E x y) : E (conj z x) (conj z y) := by
    have eq : conj (conj z y) (conj z x) = conj z (conj y x) := by
      simp [conj, GroupLaw.assoc]
    change Related (conj z x) (conj (conj z y) (conj z x))
    rw [eq]
    exact related_conj z rel
  constructor
  · intro h
    have back := transport (z := ι g) h
    simpa only [← conj_comp, GroupLaw.inv_mul, one_conj] using back
  · exact transport



def InfiniteSet (s : G → Prop) := ∀ xs : List G, ∃ x, s x ∧ x ∉ xs

def conjugated (g : G) (s : Subgroup G) : Subgroup G where
  mem x := s.mem (conj (ι g) x)
  one := by simpa using s.one
  mul hx hy := by rw [conj_mul]; exact s.mul hx hy
  inv hx := by rw [conj_inv]; exact s.inv hx

@[local simp] theorem in_conjugated (g x : G) (s : Subgroup G) :
    (conjugated g s).mem (conj g x) ↔ s.mem x := by
  simp [conjugated, ← conj_comp]

theorem infinite_conjugated {s : Subgroup G} (g : G) (inf : InfiniteSet s.mem) :
    InfiniteSet (conjugated g s).mem := by
  intro xs
  obtain ⟨x, hx, fresh⟩ := inf (xs.map (conj (ι g)))
  refine ⟨conj g x, (in_conjugated g x s).mpr hx, ?_⟩
  intro appears
  exact fresh (List.mem_map.mpr ⟨_, appears, by simp [← conj_comp]⟩)

/-- Consequences needed of an infinite virtually cyclic group. -/
structure RankOne (s : Subgroup G) : Prop where
  same : ∀ {x y}, s.mem x → s.mem y → InfiniteOrder x → InfiniteOrder y → Related x y
  witness : ∀ (v : Subgroup G), (∀ x, v.mem x → s.mem x) → InfiniteSet v.mem →
    ∃ x, v.mem x ∧ InfiniteOrder x

/-- Right-coset data for an infinite cyclic subgroup of finite index.
The representative function is only constrained on members of s. -/
structure CyclicCover (s : Subgroup G) where
  generator : G
  infinite : InfiniteOrder generator
  representatives : List G
  classOf : G → G
  covers : ∀ x, s.mem x → classOf x ∈ representatives
  sameClass : ∀ x y, s.mem x → s.mem y → classOf x = classOf y →
    ∃ n, UpToInv (x ⋆ ι y) (pow generator n)

private theorem subgroup_pow (s : Subgroup G) {x : G} (hx : s.mem x) (n : Nat) : s.mem (pow x n) := by
  induction n with
  | zero => exact s.one
  | succ n ih => exact s.mul ih hx

omit [GroupLaw G] in
private theorem repeated_class (reps : List G) (f : Nat → G) (contained : ∀ n, f n ∈ reps) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  classical
  apply Classical.byContradiction
  intro noPair
  have inj : ∀ a b : Nat, a ≠ b → f a ≠ f b := by
    intro a b ne eq
    by_cases lt : a < b
    · exact noPair ⟨a, b, lt, eq⟩
    · exact noPair ⟨b, a, by omega, eq.symm⟩
  let domain := List.range (reps.length + 1)
  have nodup : (domain.map f).Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp (fun h => inj _ _ h))
  have small := nodup.length_le_of_subset (l₂ := reps) (fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact contained i)
  simp [domain] at small
  omega

theorem infinite_set_of_order (s : Subgroup G) {x : G} (hx : s.mem x) (inf : InfiniteOrder x) :
    InfiniteSet s.mem := by
  classical
  intro xs
  apply Classical.byContradiction
  intro none
  have inside (n : Nat) : pow x n ∈ xs := by
    apply Classical.byContradiction
    intro away
    exact none ⟨_,subgroup_pow s hx n,away⟩
  obtain ⟨i,j,lt,eq⟩ := repeated_class xs (pow x) inside
  have expanded : pow x j = pow x (j-i) ⋆ pow x i := by
    rw [← pow_add]; congr 1; omega
  have multiplied := congrArg (fun a => a ⋆ ι (pow x i)) (eq.trans expanded)
  exact inf (j-i) (by omega) (by simpa [GroupLaw.assoc] using multiplied.symm)

private theorem infinite_pow {x : G} (inf : InfiniteOrder x) {m : Nat} (hm : 0 < m) :
    InfiniteOrder (pow x m) := by
  intro n hn
  rw [pow_mul]
  exact inf _ (Nat.mul_pos hm hn)

private theorem infinite_inv {x : G} (inf : InfiniteOrder x) : InfiniteOrder (ι x) := by
  intro n hn bad
  have undo := congrArg GroupLaw.inv bad
  exact inf n hn (by simpa using undo)

theorem related_to_cover {s : Subgroup G} (cover : CyclicCover s) {x : G}
    (hx : s.mem x) (inf : InfiniteOrder x) : Related x cover.generator := by
  obtain ⟨i, j, less, same⟩ := repeated_class cover.representatives
    (fun n => cover.classOf (pow x n)) (fun n => cover.covers _ (subgroup_pow s hx n))
  obtain ⟨n, sign⟩ := cover.sameClass _ _ (subgroup_pow s hx j) (subgroup_pow s hx i) same.symm
  have diff : pow x j ⋆ ι (pow x i) = pow x (j - i) := by
    have rewritePower : pow x j = pow x (j - i) ⋆ pow x i := by
      rw [← pow_add]; congr 1; omega
    rw [rewritePower, GroupLaw.assoc, GroupLaw.mul_inv, GroupLaw.mul_one]
  rw [diff] at sign
  have hn : 0 < n := by
    cases n with
    | zero =>
      exfalso
      apply inf (j - i) (by omega)
      simpa [UpToInv, pow] using sign
    | succ => omega
  exact ⟨j - i, n, by omega, hn, sign⟩

theorem rank_one_of_cover {s : Subgroup G} (cover : CyclicCover s) : RankOne s where
  same hx hy ix iy := related_trans (related_to_cover cover hx ix) (related_symm (related_to_cover cover hy iy))
  witness v contained unbounded := by
    classical
    let chooseRep := fun r : G => if h : ∃ y, v.mem y ∧ cover.classOf y = r then
      Classical.choose h else 𝟙
    obtain ⟨x, hx, outside⟩ := unbounded (cover.representatives.map chooseRep)
    let y := chooseRep (cover.classOf x)
    have occurs : ∃ z, v.mem z ∧ cover.classOf z = cover.classOf x := ⟨x, hx, rfl⟩
    have hy : v.mem y ∧ cover.classOf y = cover.classOf x := by
      simpa [y, chooseRep, occurs] using Classical.choose_spec occurs
    have different : x ⋆ ι y ≠ 𝟙 := by
      intro eq
      apply outside
      have undo := congrArg (fun n => n ⋆ y) eq
      have same : x = y := by simpa [GroupLaw.assoc] using undo
      exact List.mem_map.mpr ⟨cover.classOf x, cover.covers _ (contained _ hx), same.symm⟩
    obtain ⟨n, sign⟩ := cover.sameClass _ _ (contained _ hx) (contained _ hy.1) hy.2.symm
    refine ⟨x ⋆ ι y, v.mul hx (v.inv hy.1), ?_⟩
    have pos : 0 < n := by
      cases n with
      | zero => exact False.elim (different (by simpa [UpToInv, pow] using sign))
      | succ => omega
    have inf := infinite_pow cover.infinite pos
    rcases sign with same | opposite
    · exact same ▸ inf
    · exact opposite ▸ infinite_inv inf

/-- Consequence of the local virtually cyclic commensurator theorem. -/
def LocalLines (G : Type) [GroupLaw G] : Prop :=
  ∀ {a g : G}, InfiniteOrder a → E a g → InfiniteOrder g → Related a g

theorem local_lines_of_rank_one
    (localCover : ∀ {a g : G}, InfiniteOrder a → E a g →
      ∃ s : Subgroup G, s.mem a ∧ s.mem g ∧ RankOne s) : LocalLines G := by
  intro a g ha eg hg
  obtain ⟨s, sa, sg, small⟩ := localCover ha eg
  exact small.same sa sg ha hg

theorem self_normalizing (localLines : LocalLines G) {a g : G} (ha : InfiniteOrder a)
    (normalizes : ∀ x, E a x → E a (conj g x)) : E a g :=
  localLines ha (normalizes a (e_refl a)) (infinite_conj g ha)

structure Coordinate (h k : Subgroup G) (a : G) : Prop where
  infinite : InfiniteOrder a
  components : ∀ x, h.mem x → E a x
  gaps : ∀ x, k.mem x → E a x

private theorem coordinate_from_first {h k : Subgroup G} (large : InfiniteSet h.mem)
    (rank : RankOne h) (commute : ∀ x, h.mem x → ∀ y, k.mem y → x ⋆ y = y ⋆ x) :
    ∃ a, Coordinate h k a := by
  obtain ⟨a, ha, inf⟩ := rank.witness h (fun _ hx => hx) large
  refine ⟨a, inf, ?_, ?_⟩
  · intro x hx
    exact rank.same ha (h.mul (h.mul hx ha) (h.inv hx)) inf (infinite_conj x inf)
  · intro y hy
    have fixed : conj y a = a := by
      rw [conj, ← commute a ha y hy, GroupLaw.assoc, GroupLaw.mul_inv, GroupLaw.mul_one]
    simpa [E, fixed] using related_refl a

theorem coordinate_exists {h k : Subgroup G} (largeH : InfiniteSet h.mem)
    (largeK : InfiniteSet k.mem) (oneSide : RankOne h ∨ RankOne k)
    (commute : ∀ x, h.mem x → ∀ y, k.mem y → x ⋆ y = y ⋆ x) :
    ∃ a, Coordinate h k a := by
  rcases oneSide with rank | rank
  · exact coordinate_from_first largeH rank commute
  · obtain ⟨a, data⟩ := coordinate_from_first largeK rank (fun y hy x hx => (commute x hx y hy).symm)
    exact ⟨a, data.infinite, data.gaps, data.components⟩

/-- If the child's component group has no infinite-order element, it is
the transported *parent gap group* which supplies the common axis. -/
theorem parent_child_axes (localLines : LocalLines G) {ha ka hb kb : Subgroup G}
    {a b : G} (ca : Coordinate ha ka a) (cb : Coordinate hb kb b) (R : G)
    (largeKA : InfiniteSet ka.mem) (largeHB : InfiniteSet hb.mem)
    (oneSideB : RankOne hb ∨ RankOne kb)
    (componentsUp : ∀ x, hb.mem x → ha.mem (conj (ι R) x))
    (gapsDown : ∀ x, ka.mem x → kb.mem (conj R x)) : Related (conj R a) b := by
  have common : ∃ y, InfiniteOrder y ∧ E a y ∧ E b (conj R y) := by
    classical
    by_cases has : ∃ x, hb.mem x ∧ InfiniteOrder x
    · obtain ⟨x, hx, inf⟩ := has
      refine ⟨conj (ι R) x, infinite_conj _ inf, ca.components _ (componentsUp x hx), ?_⟩
      simpa only [← conj_comp, GroupLaw.mul_inv, one_conj] using cb.components x hx
    · have rank : RankOne kb := oneSideB.resolve_left
          (fun bad => has (bad.witness hb (fun _ h => h) largeHB))
      have subset : ∀ x, (conjugated R ka).mem x → kb.mem x := by
        intro x hx
        simpa only [← conj_comp, GroupLaw.mul_inv, one_conj] using gapsDown _ hx
      obtain ⟨x, hx, inf⟩ := rank.witness _ subset (infinite_conjugated R largeKA)
      refine ⟨conj (ι R) x, infinite_conj _ inf, ca.gaps _ hx, ?_⟩
      simpa only [← conj_comp, GroupLaw.mul_inv, one_conj] using cb.gaps x (subset x hx)
  obtain ⟨y, inf, ay, by'⟩ := common
  exact related_trans (related_conj R (localLines ca.infinite ay inf))
    (related_symm (localLines cb.infinite by' (infinite_conj R inf)))

theorem parent_child_commensurators {a b R : G} (line : Related (conj R a) b) (x : G) :
    E a x ↔ E b (conj R x) := (e_conj_iff R a x).symm.trans (e_iff_of_related line _)

/-- Relative position of the two selected frames, expressed in the common model. -/
theorem frame_coefficient (localLines : LocalLines G) {model a b R sA sB : G}
    (inf : InfiniteOrder model)
    (frameA : ∀ x, E a x ↔ E model (conj (ι sA) x))
    (frameB : ∀ x, E b x ↔ E model (conj (ι sB) x))
    (aligned : ∀ x, E a x ↔ E b (conj R x)) :
    E model (ι sB ⋆ R ⋆ sA) := by
  apply self_normalizing localLines inf
  intro x hx
  have lifted := (frameA (conj sA x)).mpr (by simpa only [← conj_comp, GroupLaw.inv_mul, one_conj] using hx)
  have moved := (frameB _).mp ((aligned _).mp lifted)
  simpa only [conj_comp] using moved

/-- Equality of right cosets E p = E q. -/
def CosetEq (model p q : G) : Prop := E model (p ⋆ ι q)

theorem coset_right (model p q x : G) : CosetEq model (p ⋆ x) (q ⋆ x) ↔ CosetEq model p q := by
  simp [CosetEq, GroupLaw.assoc]

/-- Both endpoints at the entrance to the two child components, including
the three different fixed conjugators appearing on the second side. -/
theorem child_entrances {model a b R sA sB uA uB tA tB L L' : G}
    (frameA : ∀ x, E a x → E model (conj (ι sA) x))
    (frameB : ∀ x, E b x → E model (conj (ι sB) x))
    (coeff : E model (ι sB ⋆ R ⋆ sA))
    (baseComponent : E a (ι uA ⋆ L ⋆ uB ⋆ R))
    (baseGap : E b (R ⋆ tA ⋆ L' ⋆ ι tB)) :
    CosetEq model (ι sA ⋆ ι uA ⋆ L) (ι sB ⋆ ι uB) ∧
    CosetEq model (ι sA ⋆ tA ⋆ L') (ι sB ⋆ tB) := by
  let group := commensurator model
  have inverse : group.mem (ι (ι sB ⋆ R ⋆ sA)) := group.inv coeff
  constructor
  · have product := group.mul (frameA _ baseComponent) inverse
    change E model (_ ⋆ _) at product
    simpa [CosetEq, conj, GroupLaw.assoc] using product
  · have product := group.mul inverse (frameB _ baseGap)
    change E model (_ ⋆ _) at product
    simpa [CosetEq, conj, GroupLaw.assoc] using product

end MullerSchupp.ParentCosets
