import WNPlaneFreePowers
import WNPlaneTwoPowerOrders

/-! Uniform in all relation lengths, the large powers of a finite
family satisfy no nonempty cyclically direction-reduced relation. In
particular products of large powers of two distinct directions have
infinite order. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T I : Type} [Group G]

def orientation (a : I→G) (s : I×Bool) : G := if s.2 then (a s.1)⁻¹ else a s.1

def powered (a : I→G) (p : I→ℕ) : PowerAlphabet G where
  letters := {g | ∃s:I×Bool,∃k:ℕ,0<k ∧ g=orientation a s^(p s.1*k)}
  inv := by
    rintro g ⟨⟨s,b⟩,k,h,rfl⟩
    refine ⟨(s,!b),k,h,?_⟩
    cases b <;> simp [orientation,inv_pow]
  pow := by
    rintro g ⟨s,k,h,rfl⟩ n hn
    exact ⟨s,k*n,Nat.mul_pos h hn,by rw [←pow_mul,Nat.mul_assoc]⟩

theorem independent_powers [Finite I] {ev:T→G} (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (a : I→G) (live : ∀i,InfiniteOrder (a i)) :
    ∃B:ℕ,0<B ∧ ∀p:I→ℕ,(∀i,B≤p i)→∀w,¬CyclicRelation (powered a p) w := by
  classical
  let _ : Fintype (I×Bool) := Fintype.ofFinite _
  have lang := word_problem_pull m (Finset.univ : Finset (I×Bool)).toList (by simp) (orientation a) wp
  have inf (s : I×Bool) : InfiniteOrder (orientation a s) := by
    unfold orientation; split
    · exact infinite_inverse (live _)
    · exact live _
  obtain ⟨S,gen,finite⟩ := Group.fg_iff.mp (fg_of_marking m)
  have no := no_equal_identity m wp finite gen (TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp))
    (fun z h => WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp finite h)
  obtain ⟨B,pos,free⟩ := uniform_relations _ inf lang no
  refine ⟨B,pos,fun p bound => free (powered a p) ?_⟩
  rintro g ⟨s,k,h,rfl⟩
  exact ⟨s,p s.1*k,(bound _).trans (Nat.le_mul_of_pos_right _ h),rfl⟩

omit [Group G] in
private theorem append_alternating (a b : G) (r t : ℕ) :
    alternating a b r++alternating a b t=alternating a b (r+t) := by
  induction r with
  | zero => simp [alternating]
  | succ r ih => simp only [Nat.succ_add,alternating,List.cons_append,ih]

private theorem separated_alternating {a b : G} (ab : ¬Related a b) (k : ℕ) :
    WellNestedWordProblem.PowerRays.separated (alternating a b k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨ab,?_⟩
    cases k with
    | zero => trivial
    | succ _ => exact ⟨fun h => ab (MullerSchupp.ParentCosets.related_symm h),ih⟩

theorem different_powers {ev:T→G} (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) : WellNestedWordProblem.SimultaneousOrder.DifferentPowers G := by
  intro a b ia ib apart
  let base : Bool→G := fun s => if s then b else a
  have active (s : Bool) : InfiniteOrder (base s) := by
    have inf (g : G) (v : ¬IsOfFinOrder g) : InfiniteOrder g := fun n hn h =>
      v (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,(natPow_project g n).symm.trans h⟩)
    cases s with | false => exact inf a ia | true => exact inf b ib
  obtain ⟨B,positive,free⟩ := independent_powers tf m wp base active
  refine ⟨B,fun l n hl hn fin => ?_⟩
  let p : Bool→ℕ := fun s => if s then n else l
  have bound (s : Bool) : B≤p s := by cases s <;> assumption
  let S := powered base p
  have ma : a^l∈S.letters := ⟨(false,false),1,by decide,by simp [p,orientation,base]⟩
  have mb : b^n∈S.letters := ⟨(true,false),1,by decide,by simp [p,orientation,base]⟩
  have ab : ¬Related (a^l) (b^n) := by
    have u : Related (a^l) a := by simpa only [natPow_project] using WellNestedWordProblem.PowerRays.related_power a (positive.trans_le hl)
    have v : Related (b^n) b := by simpa only [natPow_project] using WellNestedWordProblem.PowerRays.related_power b (positive.trans_le hn)
    exact fun e => apart (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm u) (MullerSchupp.ParentCosets.related_trans e v))
  obtain ⟨r,pos,unit⟩ := fin.exists_pow_eq_one
  apply free p bound (alternating (a^l) (b^n) r)
  refine ⟨?_,?_,?_,?_⟩
  · cases r with | zero => omega | succ r => simp [alternating]
  · have members (k : ℕ) : ∀g∈alternating (a^l) (b^n) k,g∈S.letters := by
      induction k with
      | zero => simp [alternating]
      | succ k ih => simpa [alternating,ma,mb] using ih
    exact members r
  · rw [append_alternating]; exact separated_alternating ab _
  · have eval (k : ℕ) : (alternating (a^l) (b^n) k).prod=(a^l*b^n)^k := by
      induction k with | zero => simp [alternating] | succ k ih => simp [alternating,ih,pow_succ',mul_assoc]
    exact (eval r).trans unit

theorem simultaneous_infinite {H J : Type} [Group H] {ev : T→G} (tf : TorsionFiniteWP)
    (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1}) (f : J→H→*G) (s : Finset J)
    (witness : ∀i∈s,∃h,¬IsOfFinOrder (f i h)) : ∃h,∀i∈s,¬IsOfFinOrder (f i h) :=
  WellNestedWordProblem.SimultaneousOrder.simultaneous (different_powers tf m wp) f s witness

#print axioms simultaneous_infinite
#print axioms independent_powers
#print axioms different_powers
end WNPlane.ShortCoset
