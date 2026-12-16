import WNPlaneShortCoset

/-! The endpoints of a minimum-length reduced equal-exponent identity
have different cyclic directions. Taking a common power merges endpoints
on the same line, also when their signed exponents cancel exactly. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (pow Related InfiniteOrder)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {G : Type} [Group G]

private theorem infinite_power {a : G} (ha : InfiniteOrder a) {p : ℕ} (hp : 0<p) :
    InfiniteOrder (a^p) := by
  intro n hn unit
  apply ha (p*n) (Nat.mul_pos hp hn)
  exact (natPow_project _ _).trans ((pow_mul a p n).trans ((natPow_project _ _).symm.trans unit))

theorem infinite_inverse {a : G} (ha : InfiniteOrder a) : InfiniteOrder a⁻¹ := by
  intro n hn unit
  apply ha n hn
  rw [natPow_project] at unit ⊢
  rw [inv_pow] at unit
  exact inv_eq_one.mp unit

theorem inverse_line (a : G) : Related a⁻¹ a :=
  ⟨1,1,by decide,by decide,Or.inr (by rw [MullerSchupp.ParentCosets.pow_one,MullerSchupp.ParentCosets.pow_one]; rfl)⟩

private theorem positive_line (a : G) {p : ℕ} (hp : 0<p) : Related (a^p) a :=
  (natPow_project a p) ▸ WellNestedWordProblem.PowerRays.related_power a hp

private theorem signed_status {z : G} (hi : InfiniteOrder z) (e : ℤ) :
    z^e=1 ∨ InfiniteOrder (z^e) ∧ Related (z^e) z := by
  cases e with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    cases n with
    | zero => exact Or.inl (pow_zero z)
    | succ n => exact Or.inr ⟨infinite_power hi (by omega),positive_line _ (by omega)⟩
  | negSucc n =>
    rw [zpow_negSucc]
    exact Or.inr ⟨infinite_inverse (infinite_power hi (by omega)),
      MullerSchupp.ParentCosets.related_trans (inverse_line _) (positive_line _ (by omega))⟩

theorem merge (a b : G) (infa : InfiniteOrder a) (common : Related a b) :
    ∃ N : ℕ,0<N ∧ ∃c:G,(c=1 ∨ InfiniteOrder c ∧ Related c b) ∧
      ∀t:ℕ,b^(N*t)*a^(N*t)=c^t := by
  obtain ⟨p,q,hp,hq,sg⟩ := common
  let z := a^p
  have zi : InfiniteOrder z := infinite_power infa hp
  have chooseSign : ∃k:ℤ,b^q=z^k := by
    rcases sg with same|flip
    · exact ⟨1,by rw [zpow_one]; simpa only [natPow_project] using same.symm⟩
    · refine ⟨-1,?_⟩
      rw [zpow_neg_one]
      change pow a p=(pow b q)⁻¹ at flip
      rw [natPow_project,natPow_project] at flip
      exact (by simpa only [inv_inv] using (congrArg (·⁻¹) flip).symm : b^q=(a^p)⁻¹)
  obtain ⟨k,ek⟩ := chooseSign
  let N := p*q
  let e : ℤ := k*(p:ℤ)+(q:ℤ)
  have aa : a^N=z^q := pow_mul _ _ _
  have bb : b^N=(z^k)^p := by rw [←ek,←pow_mul,Nat.mul_comm q p]
  have merged : b^N*a^N=z^e := by rw [aa,bb]; simp [e,zpow_add,zpow_mul]
  have commute : Commute (b^N) (a^N) := by rw [aa,bb]; exact ((((Commute.refl z).zpow_left k).pow_left p).pow_right q)
  have zb := MullerSchupp.ParentCosets.related_trans (positive_line a hp) (show Related a b from ⟨p,q,hp,hq,sg⟩)
  refine ⟨N,Nat.mul_pos hp hq,z^e,(signed_status zi e).imp_right (fun h => ⟨h.1,MullerSchupp.ParentCosets.related_trans h.2 zb⟩),?_⟩
  intro t
  rw [pow_mul b N t,pow_mul a N t,←commute.mul_pow,merged]

private theorem transfer {xs ys : List G} (pairs : List.Forall₂ Related xs ys) (sep : separated xs) :
    separated ys := by
  induction pairs with
  | nil => trivial
  | @cons a b as_ bs first rest ih =>
    cases rest with
    | nil => trivial
    | cons second _ =>
      refine ⟨fun e => sep.1 (MullerSchupp.ParentCosets.related_trans first (MullerSchupp.ParentCosets.related_trans e (MullerSchupp.ParentCosets.related_symm second))),ih sep.2⟩

private theorem map_pairs (w : List G) {n : ℕ} (pos : 0<n) : List.Forall₂ Related w (w.map (·^n)) := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .cons (MullerSchupp.ParentCosets.related_symm (positive_line a pos)) ih

private theorem append_pairs {p q p' q' : List G} (h : List.Forall₂ Related p q) (h' : List.Forall₂ Related p' q') :
    List.Forall₂ Related (p++p') (q++q') := by
  induction h with | nil => exact h' | cons v _ ih => exact .cons v ih

private theorem pure_map (w : List G) (n t : ℕ) : pure (w.map (·^n)) t=pure w (n*t) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change pow (a^n) t * pure (w.map (·^n)) t=pow a (n*t)*pure w (n*t)
    rw [natPow_project,natPow_project,ih,pow_mul]

private theorem middle_sep (l : List G) (b : G) (s : separated (l++[b])) : separated l := by
  induction l with
  | nil => trivial
  | cons x xs ih => cases xs with | nil => trivial | cons y ys => exact ⟨s.1,ih s.2⟩

private theorem tail_sep (a : G) (w : List G) (s : separated (a::w)) : separated w := by
  cases w with | nil => trivial | cons b ws => exact s.2

theorem endpoints_distinct (a b : G) (middle : List G)
    (no : NoShortIdentity G (a::(middle++[b])).length)
    (sep : separated (a::(middle++[b]))) (live : ∀g∈a::(middle++[b]),InfiniteOrder g)
    (unit : ∀t:ℕ,pure (a::(middle++[b])) t=1) : ¬Related a b := by
  intro rel
  have mid : 0 < middle.length := by
    by_contra! h
    have eq : middle=[] := List.length_eq_zero_iff.mp (by omega)
    subst middle
    exact sep.1 rel
  obtain ⟨N,pos,c,info,combine⟩ := merge a b (live a (by simp)) rel
  let w := middle.map (·^N)
  have wl : w.length=middle.length := List.length_map _
  have alive : ∀g∈w,InfiniteOrder g := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact infinite_power (live z (by simp [hz])) pos
  have last (t : ℕ) : pure w t*c^t=1 := by
    have u := unit (N*t)
    change pow a (N*t)*MullerSchupp.GrammarDifferences.read _ (middle++[b])=1 at u
    rw [MullerSchupp.GrammarDifferences.read_append,natPow_project] at u
    change a^(N*t)*(pure middle (N*t)*(pow b (N*t)*1))=1 at u
    rw [natPow_project,mul_one] at u
    rw [←combine,pure_map]
    have e := congrArg (fun y => (a^(N*t))⁻¹*y*a^(N*t)) u
    simpa [mul_assoc] using e
  have se := tail_sep a (middle++[b]) sep
  rcases info with rfl|⟨ci,cb⟩
  · apply no w (by omega) (by simp [w]) (transfer (map_pairs _ pos) (middle_sep _ _ se)) alive
    intro t; simpa using last t
  · have pairs : List.Forall₂ Related (middle++[b]) (w++[c]) :=
      append_pairs (map_pairs _ pos) (.cons (MullerSchupp.ParentCosets.related_symm cb) .nil)
    apply no (w++[c]) (by simp) (by simp [w]) (transfer pairs se) (fun g hg =>
      (List.mem_append.mp hg).elim (alive g) (fun he => (List.mem_singleton.mp he) ▸ ci))
    intro t
    change MullerSchupp.GrammarDifferences.read _ (w++[c])=1
    rw [MullerSchupp.GrammarDifferences.read_append]
    change pure w t*(pow c t*1)=1
    rw [mul_one,natPow_project]
    exact last t

#print axioms endpoints_distinct
end WNPlane.ShortCoset
