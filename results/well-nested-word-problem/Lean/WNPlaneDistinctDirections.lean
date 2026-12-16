import WNPlaneShortCoset
import WNPlaneDirectionTimes

/-! Distinct first and last directions cannot be carried to each other
at unbounded times by a shorter intervening word. This is the pairwise
separation step in the minimum-length equal-power argument. -/
namespace WNPlane.ShortCoset
open WellNestedMCFG WellNestedWordProblem.PowerRays
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (pow Related InfiniteOrder conj)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

def commensuratorSubgroup (a : G) : Subgroup G where
  carrier := {g | (MullerSchupp.ParentCosets.commensurator a).mem g}
  one_mem' := (MullerSchupp.ParentCosets.commensurator a).one
  mul_mem' := (MullerSchupp.ParentCosets.commensurator a).mul
  inv_mem' := (MullerSchupp.ParentCosets.commensurator a).inv

private theorem quotient_transporter {a b g k : G} (now : Related a (conj g b)) (start : Related a (conj k b)) :
    g*k⁻¹∈commensuratorSubgroup a := by
  have h := MullerSchupp.ParentCosets.related_conj (g*k⁻¹) start
  have back : conj (g*k⁻¹) (conj k b)=conj g b := by
    change (g*k⁻¹)*(k*b*k⁻¹)*(g*k⁻¹)⁻¹=g*b*g⁻¹
    simp [mul_assoc]
  rw [back] at h
  exact MullerSchupp.ParentCosets.related_trans now (MullerSchupp.ParentCosets.related_symm h)

theorem separated_transport {ev:T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (z b a : G) (w : List G)
    (growth : RelativePolynomial S (commensuratorSubgroup z)) (local_ : MullerSchupp.ParentCosets.LocalLines G)
    (iz : InfiniteOrder z) {M : ℕ} (no : NoShortIdentity G M) (short : (a::w).length+1<M)
    (s : separated (a::w)) (live : ∀g∈a::w,InfiniteOrder g) (diff : ¬Related z a) :
    ∃ B : ℕ,∀n>B,¬Related z (conj (pure (a::w) n) b) := by
  by_contra! many
  have eval (t : ℕ) : read (WellNestedWordProblem.Geometry.Itineraries.val (fun _ => t)) (code (a::w) 1)=pure (a::w) t :=
    (code_val _ _ _).trans (mul_one _)
  have recur := DirectionTimes.progression m wp (code (a::w) 1) z b (by
    intro B
    obtain ⟨t,ht,h⟩ := many B
    exact ⟨t,ht,by simpa only [eval] using h⟩)
  obtain ⟨u,h,pos,ap⟩ := recur
  have all (n : ℕ) : Related z (conj (pure (a::w) (u+n*h)) b) := by
    simpa only [eval] using ap n
  have start : Related z (conj (pure (a::w) u) b) := by simpa using all 0
  have none := no_short_coset m wp fin gen (commensuratorSubgroup z) growth z (fun c hc ic => local_ iz hc ic)
    no a w short s live diff u h pos (pure (a::w) u)⁻¹
  exact none fun n => quotient_transporter (all n) start

#print axioms separated_transport
end WNPlane.ShortCoset
