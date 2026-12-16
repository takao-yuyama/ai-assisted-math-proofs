import WNGeometryCosetShadow

/-! Nested cones in a non-virtually-free quasiconvex subgroup avoid
all translates of a prescribed quasiconvex virtually free subgroup.
No boundary compactification or convergence group action is assumed. -/
namespace WellNestedWordProblem.Geometry.Walls.Product
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem span (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (x:Nat→G) (K:Nat) (grow:∀n,mag m (x n)+C ≤ mag m (x (n+1)))
    (near:∀n,2*mag m (x n)-K≤gp m (x n) (x (n+1))) (i j:Nat) (ij:i<j) :
    2*mag m (x i)-K-C≤gp m (x i) (x j) := by
  have all (d i:Nat) : 2*mag m (x i)-K-C≤gp m (x i) (x (i+d+1)) := by
    induction d generalizing i with
    | zero => simpa using (show 2*mag m (x i)-K-C≤gp m (x i) (x (i+1)) by have := near i; omega)
    | succ d ih =>
      have one := near i
      have two := ih (i+1)
      have next := grow i
      have mid := four m C hyp (x i) (x (i+1)) (x (i+(d+1)+1))
      rw [show i+1+d+1=i+(d+1)+1 by omega] at two
      omega
  simpa only [show i+(j-i-1)+1=j by omega] using all (j-i-1) i

theorem cone_sequence (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (V H:Subgroup G) (Q P:Nat) (qc:IsQuasiconvex m V Q) (qH:IsQuasiconvex m H P)
    (hf:FreeSub H) (non:¬FreeSub V) :
    ∃x:Nat→G,(∀n,x n∈V) ∧ (∀n,n≤(wordDistance m).d 1 (x n)) ∧
      ∀z:G,∃K N:Nat,∀n,N ≤ n → ∀h∈H,gp m (x n) (z*h)≤K := by
  classical
  let O := wordDistance m
  let _ : Finite T := Finite.of_surjective (fun a:{t:T // t∈m.letters}=>a.val) (fun t=>⟨⟨t,m.all t⟩,rfl⟩)
  let _ : Countable G := (show Function.Surjective (MullerSchupp.GrammarDifferences.read ev) from m.generates).countable
  obtain ⟨e,onto⟩ := exists_surjective_nat G
  let K := 2*Q+2*C
  let a := K+3*C+1
  have unbounded (n:Nat) : ∃v∈V,n≤O.d 1 v := by
    by_contra! bound
    apply non (free_of_coset_cover m H V hf 1 n ?_)
    intro v hv
    exact ⟨1,H.one_mem,by simp only [mul_one]; rw [O.symm v 1]; exact (bound v hv).le⟩
  have step (x:V) (z:G) : ∃u:V,
      O.d 1 x.val+C+1 ≤ O.d 1 u.val ∧
      2*mag m x.val-K ≤ gp m x.val u.val ∧
      ∀h∈H,gp m u.val (z*h) < 2*mag m u.val-2*a := by
    obtain ⟨R,gap⟩ := shadow_gap m C hyp H P qH z a
    obtain ⟨L,avoid⟩ := uniform_coset_escape m H V hf non R
    obtain ⟨y,hy,depth,progress⟩ := extend m C hyp V Q qc unbounded x x.property (O.d 1 x+C+a+2*L+1)
    obtain ⟨u,hu,close,away⟩ := avoid z y hy
    change O.d 1 x+C+a+2*L+1≤O.d 1 y at depth
    change O.d y u≤L at close
    have t := O.triangle 1 u y
    rw [O.symm u y] at t
    refine ⟨⟨u,hu⟩,by change O.d 1 x.val+C+1 ≤ O.d 1 u; omega,?_,gap u (by change a≤O.d 1 u; omega) away⟩
    have p := perturb m C hyp x.val y u (2*Q+C) L (by simpa using progress)
      (by change O.d 1 x+L≤O.d 1 y; omega) close
    dsimp [K]; push_cast at p ⊢; omega
  choose f grows near gaps using step
  let v : Nat→V := fun n=>Nat.rec (1:V) (fun i u=>f u (e i)) n
  let x := fun n=>(v n).val
  have eq (n:Nat) : v (n+1)=f (v n) (e n) := rfl
  have rad (n:Nat) : O.d 1 (x n)+C+1 ≤ O.d 1 (x (n+1)) := grows (v n) (e n)
  have build (n:Nat) : 2*mag m (x n)-K≤gp m (x n) (x (n+1)) := near (v n) (e n)
  have grow (n:Nat) : mag m (x n)+C ≤ mag m (x (n+1)) := by
    change (O.d 1 (x n):Int)+C≤O.d 1 (x (n+1)); have := rad n; omega
  refine ⟨x,fun n=>(v n).property,?_,?_⟩
  · intro n; change n≤O.d 1 (x n)
    induction n with | zero => omega | succ n ih => have := rad n; omega
  · intro g; obtain ⟨i,rfl⟩ := onto g
    let s := i+1
    refine ⟨2*O.d 1 (x s)+C,s,?_⟩
    intro n later h hh
    have gap : gp m (x s) (e i*h) < 2*mag m (x s)-2*a := gaps (v i) (e i) h hh
    change gp m (x n) (e i*h)≤((2*O.d 1 (x s)+C:Nat):Int)
    push_cast
    have radius : mag m (x s)=(O.d 1 (x s):Int) := rfl
    by_cases same:n=s
    · rw [same]; rw [radius] at gap; omega
    have reached := span m C hyp x K grow build s n (by omega)
    have chain := four m C hyp (x s) (x n) (e i*h)
    dsimp [a] at gap
    push_cast at gap
    rw [radius] at gap reached
    omega

#print axioms cone_sequence
end WellNestedWordProblem.Geometry.Walls.Product
