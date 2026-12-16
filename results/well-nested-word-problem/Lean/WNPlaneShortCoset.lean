import WNPlanePowerProgression
import WNPowerRays
import WNPlaneCommensurator

/-! Under minimality of an equal-exponent counterexample, a shorter reduced
product whose first direction differs cannot stay in a right coset of a
subgroup with only one infinite-order direction and polynomial relative
growth, even along a prescribed nonconstant arithmetic progression. -/
namespace WNPlane.ShortCoset
open WellNestedMCFG WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.PowerRays
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.ParentCosets (pow conj Related InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

def pure (w : List G) (n : ℕ) := read (fun a => pow a n) w

def NoShortIdentity (G : Type) [Group G] (m : ℕ) := ∀w : List G, 0<w.length → w.length < m →
  separated w → (∀a∈w,InfiniteOrder a) → ¬(∀n:ℕ,pure w n=1)

def code (w : List G) (k : G) : List (Atom G Unit) :=
  w.map (fun a => .power a ()) ++ [.constant k]

theorem code_val (w : List G) (k : G) (t : ℕ) :
    Transversal.polynomial (code w k) t=pure w t*k := by
  induction w with
  | nil => exact (mul_one _).trans (one_mul _).symm
  | cons a w ih =>
    change pow a t * Transversal.polynomial (code w k) t=(pow a t*pure w t)*k
    rw [ih,mul_assoc]

def shift (w : List G) (t h : ℕ) := shifted id (fun _ => t) (fun _ => h) (1:G) w

theorem shifted_pure (w : List G) (t h s : ℕ) :
    pure (shift w t h) s*pure w t=pure w (t+s*h) := by
  have eq := (equal_at (G:=G) id (fun _ => t) (fun _ => h) s w (1:G)).symm
  change pure (shift w t h) s*(1*pure w t)=1*pure w (t+s*h) at eq
  simpa only [one_mul] using eq

theorem shift_len (w : List G) (t h : ℕ) : (shift w t h).length=w.length := by
  have all (v : List G) (x : G) : (shifted id (fun _ => t) (fun _ => h) x v).length=v.length := by
    induction v generalizing x with | nil => rfl | cons a v ih => simp [shifted,ih]
  exact all _ _

theorem shift_live (w : List G) (t h : ℕ) (pos : 0<h) (live : ∀g∈w,InfiniteOrder g) :
    ∀a∈shift w t h,InfiniteOrder a := by
  suffices all : ∀ (w : List G) (x : G), (∀g∈w,InfiniteOrder g) →
      ∀a∈shifted id (fun _ => t) (fun _ => h) x w,InfiniteOrder a from all _ _ live
  intro w
  induction w with
  | nil => simp [shifted]
  | cons a w ih =>
    intro x hw g hg
    rcases List.mem_cons.mp hg with rfl|rest
    · apply MullerSchupp.ParentCosets.infinite_conj
      intro n hn
      rw [MullerSchupp.ParentCosets.pow_mul]
      exact hw _ (by simp) _ (Nat.mul_pos pos hn)
    · exact ih _ (fun b hb => hw b (by simp [hb])) _ rest

theorem shift_separated (w : List G) (t h : ℕ) (pos : 0<h) (sep : separated w) :
    separated (shift w t h) := separated_shifted id _ _ (fun _ => pos) _ _ (by simpa)

private theorem inv_related (g : G) : Related g⁻¹ g :=
  ⟨1,1,by decide,by decide,Or.inr (by rw [MullerSchupp.ParentCosets.pow_one,MullerSchupp.ParentCosets.pow_one]; rfl)⟩

private theorem inf_iff (g : G) : InfiniteOrder g ↔ ¬IsOfFinOrder g := by
  constructor
  · intro inf fin; obtain ⟨n,hn,one⟩ := fin.exists_pow_eq_one; exact inf n hn ((natPow_project g n).trans one)
  · intro inf n hn ep
    exact inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,(natPow_project g n).symm.trans ep⟩)

theorem no_short_coset {ev:T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (H : Subgroup G)
    (growth : RelativePolynomial S H) (z : G) (line : ∀c∈H,InfiniteOrder c→Related z c)
    {M : ℕ} (no : NoShortIdentity G M)
    (a : G) (w : List G) (short : (a::w).length+1<M)
    (s : separated (a::w)) (live : ∀g∈a::w,InfiniteOrder g) (diff : ¬Related z a)
    (t₀ h₀ : ℕ) (positive : 0<h₀) (k : G) :
    ¬∀n:ℕ, pure (a::w) (t₀+n*h₀)*k ∈ H := by
  intro inside
  obtain ⟨t,h,hp,c,hc,ray⟩ := Transversal.power_subprogression m wp (code (a::w) k)
    fin gen H growth t₀ h₀ (by simpa only [code_val] using inside)
  let u := t₀+t*h₀
  let b := h*h₀
  have bpos : 0<b := Nat.mul_pos hp positive
  have base (n : ℕ) : pure (a::w) (u+n*b)=c^n*pure (a::w) u := by
    have ex := ray n
    simp only [code_val] at ex
    rw [←mul_assoc] at ex
    have date : u+n*b=t₀+(t+n*h)*h₀ := by dsimp [u,b]; ring
    apply mul_right_cancel (b:=k)
    rw [date]; exact ex
  have get (j n : ℕ) : pure (shift (a::w) u (j*b)) n=c^(n*j) := by
    apply mul_right_cancel (b:=pure (a::w) u)
    rw [shifted_pure,←Nat.mul_assoc,base]
  by_cases inf : InfiniteOrder c
  · let l := shift (a::w) u b
    have forms : l=pow a b :: shifted id (fun _ => u) (fun _ => b) (pow a u) w := by
      dsimp only [l,shift,shifted,id]
      exact congrArg₂ List.cons (MullerSchupp.ParentCosets.one_conj (pow a b))
        (congrArg (fun q => shifted id (fun _ => u) (fun _ => b) q w) (one_mul (pow a u)))
    have survives : separated (c⁻¹::l) := by
      have tail : separated l := shift_separated (a::w) u b bpos s
      rw [forms] at tail ⊢
      refine ⟨fun rel => diff ?_,tail⟩
      exact MullerSchupp.ParentCosets.related_trans (line c hc inf)
        (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (inv_related c))
          (MullerSchupp.ParentCosets.related_trans rel (related_power a bpos)))
    have cinf : InfiniteOrder c⁻¹ := (inf_iff _).mpr (fun h => (inf_iff c).mp inf (by simpa using h.inv))
    apply no (c⁻¹::l) (by simp) (by simpa [l,shift_len] using short) survives
      (fun g hgm => (List.mem_cons.mp hgm).elim (fun e => by subst g; exact cinf) (shift_live _ _ _ bpos live _))
    intro n
    change pow c⁻¹ n * pure l n=1
    have e := get 1 n
    simp [l,natPow_project,inv_pow,show pure l n=c^n by simpa [l] using e]
  · obtain ⟨j,jp,je⟩ := (Classical.not_not.mp (mt (inf_iff c).mpr inf)).exists_pow_eq_one
    let step := j*b
    have pos : 0<step := Nat.mul_pos jp bpos
    apply no (shift (a::w) u step) (by rw [shift_len]; simp) (by rw [shift_len]; omega)
      (shift_separated _ _ _ pos s) (shift_live _ _ _ pos live)
    intro n
    rw [get, Nat.mul_comm n, pow_mul, je, one_pow]

#print axioms no_short_coset
end WNPlane.ShortCoset
