import WNPlaneBigPowers
import WNGeometryPowerProjection

/-! The equal-power separation predicate used by the relative geometry
for every family of pairwise distinct infinite cyclic directions. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (InfiniteOrder Related pow)
open WellNestedWordProblem.PowerRays (separated)
open WellNestedWordProblem.Geometry.Powers
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T I : Type} [Group G]

private theorem signed_base (a : G) (live : InfiniteOrder a) (z : ℤ) (nz : z≠0) :
    InfiniteOrder (a^z) ∧ Related (a^z) a := by
  have natural (n : ℕ) (pos : 0<n) : InfiniteOrder (a^n) ∧ Related (a^n) a := by
    refine ⟨?_,(natPow_project a n) ▸ WellNestedWordProblem.PowerRays.related_power a pos⟩
    intro t ht h
    apply live (n*t) (Nat.mul_pos pos ht)
    rw [natPow_project,pow_mul]
    exact (natPow_project _ _).symm.trans h
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact natural _ (Nat.pos_of_ne_zero (fun zero => nz (by subst n; rfl)))
  | negSucc n =>
    rw [zpow_negSucc]
    obtain ⟨inf,rel⟩ := natural (n+1) (by omega)
    exact ⟨infinite_inverse inf,MullerSchupp.ParentCosets.related_trans (inverse_line _) rel⟩

private theorem eval_word (g : I→G) (xs : List (Syllable I)) (n : ℕ) :
    eval g n xs=pure (xs.map (fun p => g p.1 ^ p.2)) n := by
  have agree (a : G) (z : ℤ) : MullerSchupp.CyclicWeightCoordinates.zpow a z=a^z := by
    cases z with
    | ofNat t => exact (natPow_project _ _).trans (zpow_natCast _ _).symm
    | negSucc t => change pow a⁻¹ (t+1)=_; simp [natPow_project,zpow_negSucc,inv_pow]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,z⟩ := p
    change MullerSchupp.CyclicWeightCoordinates.zpow (g i) (z*(n:ℤ))*eval g n xs=pow ((g i)^z) n * _
    rw [agree,zpow_mul,zpow_natCast,natPow_project,ih]
    rfl

theorem geometry_big_powers_of_torsion (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (g : I→G)
    (inf : ∀i,InfiniteOrder (g i)) (diff : ∀i j,i≠j→¬Related (g i) (g j)) :
    BigPowers g := by
  classical
  let b (p : Syllable I) := g p.1 ^ p.2
  have prep (xs : List (Syllable I)) (reduced : Reduced xs) :
      separated (xs.map b) ∧ ∀y∈xs.map b,InfiniteOrder y := by
    induction xs with
    | nil => exact ⟨trivial,by simp⟩
    | cons p xs ih =>
      obtain ⟨nz,apart,rest⟩ := reduced
      obtain ⟨tail,alive⟩ := ih rest
      have current := signed_base (g p.1) (inf _) p.2 nz
      refine ⟨?_,fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ current.1) (alive _)⟩
      cases xs with
      | nil => trivial
      | cons q xs =>
        have next := signed_base (g q.1) (inf _) q.2 rest.1
        exact ⟨fun rel => diff _ _ (apart q rfl) (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm current.2) (MullerSchupp.ParentCosets.related_trans rel next.2)),tail⟩
  intro xs h hn
  by_contra! all
  obtain ⟨s,live⟩ := prep xs h
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (fg_of_marking m)
  have no := no_equal_identity m wp fin gen (TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp))
    (fun z hz => WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp fin hz) (xs.length+1)
  exact no (xs.map b) (by simpa using List.length_pos_iff.mpr hn) (by simp) s live (fun n => (eval_word g xs n).symm.trans (all n))

#print axioms geometry_big_powers_of_torsion
end WNPlane.ShortCoset
