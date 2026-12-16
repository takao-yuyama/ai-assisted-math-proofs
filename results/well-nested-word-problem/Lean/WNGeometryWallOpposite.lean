import WNGeometryWallEllipticity
import WNGeometryTreeInducedAxes
import Mathlib.Data.Fintype.Pigeonhole

/-! Opposite limiting signs at a single translated wall prohibit a
fixed vertex, even when the wall tree is not locally finite. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.NestedWallTree MullerSchupp.GroupTree WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] Electric.Combing.toGroup
variable {G W:Type} [GroupLaw G] {S:System G W}

private theorem repeated (I:Invariant S) (v:Vertex S) (w:W) (d:G) (N:Nat)
    (pos:∀n≥N,v.ori (pull I (d^n) w)=true) :
    ∃p:Nat,0<p ∧ pull I (d^p) w=w := by
  classical
  obtain ⟨ws,cover⟩:=v.finite
  let f (i:Nat):{u:W // u∈ws.toFinset}:=
    ⟨pull I (d^(N+i)) w,List.mem_toFinset.mpr (cover _ (pos _ (by omega)))⟩
  obtain ⟨i,j,ne,e⟩:=Finite.exists_ne_map_eq_of_infinite f
  have use {a b:Nat} (lt:a<b) (eq:f a=f b):∃p:Nat,0<p ∧ pull I (d^p) w=w := by
    let p:=b-a
    refine ⟨p,by dsimp [p]; omega,?_⟩
    have val:=congrArg Subtype.val eq
    change pull I (d^(N+a)) w=pull I (d^(N+b)) w at val
    rw [show N+b=p+(N+a) by dsimp [p]; omega,pow_add d p (N+a)] at val
    have mult:pull I (d^p*d^(N+a)) w=pull I (d^(N+a)) (pull I (d^p) w):=pull_mul I _ _ _
    rw [mult] at val
    exact (pull_inj I _ val).symm
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact use lt e
  · exact use gt e.symm

theorem no_fixed_of_opposite_tails (I:Invariant S) (d:G) (w:W) (b:Bool)
    (N:Nat) (stable:∀n≥N,S.side w (d^n)=b ∧ S.side w (d⁻¹^n)=!b) :
    ¬∃v:Vertex S,move I d v=v := by
  rintro ⟨v,fixed⟩
  let A:=action I
  have dg:d∈fixes A v:=fixed
  have answer (g:G) (hg:g∈fixes A v):v.ori (pull I g w)=(v.ori w ^^ S.side w g):=by
    have eq:=congrArg (fun p:Vertex S=>p.ori w) hg
    change (v.ori (pull I g w) ^^ S.side w g)=v.ori w at eq
    rw [←eq,xor_cancel]
  let c:=v.ori w ^^ b
  have forward (n:Nat) (hn:N≤n):v.ori (pull I (d^n) w)=c:=
    (answer _ ((fixes A v).pow_mem dg n)).trans (by rw [(stable _ hn).1])
  have back (n:Nat) (hn:N≤n):v.ori (pull I (d⁻¹^n) w)=!c:=by
    rw [answer _ ((fixes A v).pow_mem ((fixes A v).inv_mem dg) n),(stable _ hn).2]
    dsimp [c]; cases v.ori w <;> cases b <;> rfl
  have contra (g:G) (p:∀n≥N,v.ori (pull I (g^n) w)=true)
      (q:∀n≥N,v.ori (pull I (g⁻¹^n) w)=false):False := by
    obtain ⟨k,pk,cycle⟩:=repeated I v w g N p
    have cyc (n:Nat):pull I (g^(k*n)) w=w:=by
      induction n with
      | zero => rw [Nat.mul_zero,pow_zero]; exact pull_one I w
      | succ n ih =>
        rw [Nat.mul_succ,pow_add]
        exact (pull_mul I (g^(k*n)) (g^k) w).trans ((congrArg (pull I (g^k)) ih).trans cycle)
    have long:N≤k*N:=by nlinarith
    have a:=p _ long; rw [cyc] at a
    have b:=q _ long; rw [inv_pow] at b
    have rev:pull I (g^(k*N))⁻¹ w=w:=by
      have r:pull I (g^(k*N))⁻¹ (pull I (g^(k*N)) w)=w:=pull_restore I (g^(k*N)) w
      rwa [cyc] at r
    rw [rev,a] at b; contradiction
  cases bit:c with
  | true => exact contra d (fun i hi=>(forward i hi).trans bit) (fun i hi=>by simpa only [bit,Bool.not_true,Bool.not_false] using back i hi)
  | false =>
    apply contra d⁻¹ (fun i hi=>by simpa only [bit,Bool.not_true,Bool.not_false] using back i hi)
    intro i hi; rw [inv_inv]; exact (forward i hi).trans bit

#print axioms no_fixed_of_opposite_tails
end WellNestedWordProblem.Geometry.CyclicWallTree
