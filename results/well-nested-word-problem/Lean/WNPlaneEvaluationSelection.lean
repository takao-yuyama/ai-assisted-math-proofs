import WNPlaneEvaluationProduct

/-! Choose a single parameter for all factors and all characters that
occur in a finite list of reduced syllables. Only this finite support
is passed to the simultaneous direction-selection theorem. -/
namespace WNPlane.EvaluationProduct
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I J T : Type} [Group F] [Group G] [Group.FG F]

def base (f : I→F→*G) (a : J→G) (h : F) : I⊕J→G := Sum.elim (fun i => f i h) a

private theorem signed_power {g:G} (inf : InfiniteOrder g) {k:ℤ} (hk:k≠0) :
    InfiniteOrder (g^k) ∧ Related (g^k) g := by
  have infn (n : ℕ) (pos:0<n) : InfiniteOrder (g^n) :=
    (MapDirections.infinite_iff _).mpr (by simpa [isOfFinOrder_pow,pos.ne'] using (MapDirections.infinite_iff _).mp inf)
  have reln (n : ℕ) (pos:0<n) : Related (g^n) g := by simpa only [natPow_project] using WellNestedWordProblem.PowerRays.related_power g pos
  cases k with
  | ofNat n =>
    have pos : 0<n := Nat.pos_of_ne_zero (fun e => hk (by subst n; rfl))
    simpa only [Int.ofNat_eq_natCast,zpow_natCast] using And.intro (infn n pos) (reln n pos)
  | negSucc n =>
    rw [zpow_negSucc]
    exact ⟨ShortCoset.infinite_inverse (infn _ (by omega)),
      MullerSchupp.ParentCosets.related_trans (ShortCoset.inverse_line _) (reln _ (by omega))⟩

structure Chosen (f : I→F→*G) (a : J→G) (l : List (Letter F I J)) (excluded : List G) (h:F) : Prop where
  live : ∀s∈l,InfiniteOrder (atPoint f a h s)
  direction : ∀s∈l,Related (atPoint f a h s) (base f a h s.1)
  apart : ∀s∈l,∀t∈l,s.1≠t.1→¬Related (base f a h s.1) (base f a h t.1)
  outside_ : ∀s∈l,∀i,s.1=.inl i→∀z∈excluded,¬Related (base f a h s.1) z

theorem choose_support (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (f : I→F→*G) (large : ∀i,¬Group.IsVirtuallyCyclic (f i).range)
    (distinct : ∀i j,i≠j→¬((f i).eqLocus (f j)).FiniteIndex)
    (a : J→G) (live : ∀j,InfiniteOrder (a j)) (apart : ∀i j,i≠j→¬Related (a i) (a j))
    (l : List (Letter F I J)) (ne : ∀s∈l,s.2≠1) (excluded : List G) (exc : ∀z∈excluded,InfiniteOrder z) :
    ∃h,Chosen f a l excluded h := by
  classical
  let indices := (l.filterMap nonabelian).toFinset
  let chars := (l.filterMap character).toFinset
  let axes := (l.filterMap axis).map a
  have nonzero (q : Character F) (hq : q∈chars) : ∃x,(rational q x).toAdd≠0 := by
    obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hq)
    obtain ⟨i,t⟩ := s
    cases i with
    | inl i => contradiction
    | inr j =>
      change some t=some q at e
      obtain rfl := Option.some.inj e
      by_contra! zero
      apply ne ⟨.inr j,t⟩ hs
      apply MonoidHom.ext; intro x
      change (t x).toAdd=0
      have hx := zero x
      change ((t x).toAdd : ℚ)=0 at hx
      exact_mod_cast hx
  let g (i : ↥indices) := f i.val
  have possible (z : G) (hz : z∈axes++excluded) : InfiniteOrder z := by
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact live _
    · exact exc _ h
  obtain ⟨h,inf,separate,avoids,char_⟩ := MapDirections.all_directions tf m wp g (fun i => large _) (axes++excluded) possible rational chars nonzero
  have memI {i:I} {k:Factor F (.inl i : I⊕J)} (hx : ⟨.inl i,k⟩∈l) : i∈indices :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hx,rfl⟩)
  have memA {j:J} {q:Factor F (.inr j : I⊕J)} (hx : ⟨.inr j,q⟩∈l) : a j∈axes :=
    List.mem_map.mpr ⟨j,List.mem_filterMap.mpr ⟨_,hx,rfl⟩,rfl⟩
  have ok (s : Letter F I J) (hs:s∈l) : InfiniteOrder (atPoint f a h s) ∧ Related (atPoint f a h s) (base f a h s.1) := by
    obtain ⟨i,n⟩ := s
    cases i with
    | inl i => exact signed_power (inf ⟨i,memI hs⟩) (ne _ hs)
    | inr j =>
      have good := char_ n (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hs,rfl⟩))
      exact signed_power (live j) (fun eq => good (by change (((n h).toAdd : ℤ):ℚ)=0; rw [eq]; simp))
  refine ⟨h,fun s hs => (ok s hs).1,fun s hs => (ok s hs).2,?_,?_⟩
  · rintro ⟨i,p⟩ hp ⟨j,q⟩ hq ne'
    cases i with
    | inl i =>
      cases j with
      | inl j => exact separate ⟨i,memI hp⟩ ⟨j,memI hq⟩ (distinct _ _ (fun e => ne' (congrArg Sum.inl e)))
      | inr j => exact avoids ⟨i,memI hp⟩ (a j) (List.mem_append_left _ (memA hq))
    | inr i =>
      cases j with
      | inl j => exact fun r => avoids ⟨j,memI hq⟩ (a i) (List.mem_append_left _ (memA hp)) (MullerSchupp.ParentCosets.related_symm r)
      | inr j => exact apart i j (fun e => ne' (congrArg Sum.inr e))
  · rintro ⟨i,p⟩ hp j e z hz
    cases e
    exact avoids ⟨j,memI hp⟩ z (List.mem_append_right _ hz)

#print axioms choose_support
end WNPlane.EvaluationProduct
