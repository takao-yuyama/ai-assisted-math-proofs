import WNPowerNormalize
import WNPlaneBigPowers
import WNPathEquations

/-! A one-parameter group equation true at all sufficiently large natural
powers extends to every integer power. The geometric input is the
fixed-list big-powers theorem, so no bound uniform in list length is used. -/
namespace WellNestedWordProblem.IntegralPowerEquations
open WNPlane WNPlane.ShortCoset WellNestedWordProblem.PowerRays WellNestedWordProblem.PathEquations
open MullerSchupp.ParentCosets (InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

private theorem conjugate (c : G) (w : List G) (n : ℕ) :
    pure (w.map (MulAut.conj c)) n=c*pure w n*c⁻¹ := by
  let f := (MulAut.conj c).toMonoidHom
  change pure (w.map f) n=f (pure w n)
  rw [pure_product,pure_product,map_list_prod]
  simp [List.map_map,Function.comp_def]

private theorem flip (w : List G) (n : ℕ) :
    pure ((w.map (·⁻¹)).reverse) n=(pure w n)⁻¹ := by
  rw [pure_product,pure_product,List.prod_inv_reverse]
  simp [List.map_reverse,List.map_map,Function.comp_def,inv_pow]

def value (p : Expr G G) (z : ℤ) := p.eval (fun a => a^z)

theorem affine (p : Expr G G) (z : ℤ) :
    ∃ w : List G,∀ n : ℕ,value p (z+n)=pure w n*value p z := by
  induction p with
  | const c => exact ⟨[],fun _ => (one_mul c).symm⟩
  | var a =>
    refine ⟨[a],fun n => ?_⟩
    change a^(z+(n:ℤ))=pure [a] n*a^z
    rw [add_comm,zpow_add,zpow_natCast,pure_product]; simp
  | mul p q ih jh =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := jh
    let c := value p z
    refine ⟨v++w.map (MulAut.conj c),fun n => ?_⟩
    change value p (z+n)*value q (z+n)=_*(c*value q z)
    rw [hv,hw,show pure (v++w.map (MulAut.conj c)) n=pure v n*pure (w.map (MulAut.conj c)) n from MullerSchupp.GrammarDifferences.read_append ..,conjugate]
    simp [c,mul_assoc]
  | inv p ih =>
    obtain ⟨w,hw⟩ := ih
    let c := value p z
    refine ⟨((w.map (·⁻¹)).reverse).map (MulAut.conj c⁻¹),fun n => ?_⟩
    change (value p (z+n))⁻¹=_*c⁻¹
    rw [hw,conjugate,flip]
    simp [c,mul_assoc]

private theorem collapse (no : ∀ M : ℕ, NoShortIdentity G M) (w : List G) (c : G) (N : ℕ)
    (h : ∀ n : ℕ,N ≤ n → pure w n*c=1) : c=1 := by
  obtain ⟨d,v,hd,sep,live,eq⟩ := WellNestedWordProblem.PowerNormalize.normalize w
  have val (n : ℕ) (hn : N ≤ n) : pure v n*c=1 := by
    rw [←eq]; exact h _ (hn.trans (Nat.le_mul_of_pos_left n hd))
  by_cases em : v=[]
  · subst v
    exact (one_mul c).symm.trans (val N le_rfl)
  have lpos := List.length_pos_iff.mpr em
  have len := shift_len v N 1
  apply False.elim
  apply no (v.length+1) (shift v N 1) (by omega) (by omega)
    (shift_separated v N 1 (by decide) sep) (shift_live v N 1 (by decide) live)
  intro t
  have s := congrArg (fun a : G => a*c) (shifted_pure v N 1 t)
  simpa [mul_assoc,val N le_rfl,val (N+t) (by omega)] using s

theorem extend (no : ∀ M : ℕ, NoShortIdentity G M) (p : Expr G G) (K : ℕ)
    (eventual : ∀ n : ℕ,K ≤ n → value p n=1) (z : ℤ) : value p z=1 := by
  obtain ⟨w,hw⟩ := affine p z
  let N := ((K:ℤ)-z).toNat
  apply collapse no w _ N
  intro n above
  rw [←hw]
  have ge : (K:ℤ) ≤ z+(n:ℤ) := by dsimp [N] at above; omega
  have hz : 0 ≤ z+(n:ℤ) := by omega
  have date := eventual (z+n).toNat (by omega)
  simpa only [Int.toNat_of_nonneg hz] using date

theorem word_problem_extension (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (p : Expr G G) (K : ℕ)
    (eventual : ∀ n : ℕ,K ≤ n → value p n=1) (z : ℤ) : value p z=1 := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (fg_of_marking m)
  apply extend (fun M => no_equal_identity m wp fin gen
    (TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp))
    (fun a live => WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp fin live) M) p K eventual z

#print axioms word_problem_extension
end WellNestedWordProblem.IntegralPowerEquations
