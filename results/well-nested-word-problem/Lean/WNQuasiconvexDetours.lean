import WNHyperbolicDetours
import WNGeometryBoundedCancellation

namespace WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary WellNestedWordProblem.Geometry.RayBoundary
variable {X:Type} {D:Distance X} {A:Set X}

/-- Paths in the subset have bounded steps and length controlled by
ambient distance. The number of steps can be zero. -/
def LinearPaths (D:Distance X) (A:Set X) (L P:Nat) : Prop :=
  ∀h∈A,∀k∈A,∃(w:Nat→X) (n:Nat),w 0=h ∧ w n=k ∧ n≤P*(D.d h k+1) ∧
    (∀j≤n,w j∈A) ∧ ∀j<n,D.d (w j) (w (j+1))≤L

private theorem connector (o y:X) {d k:Nat} (far:∀h∈A,d≤D.d o h)
    (close:∃h∈A,D.d y h≤d) (endpoint:y∈A ∨ D.d o y=2*d) (room:k≤d) :
    ∃h∈A,D.d y h≤d ∧ Deep D o k y h := by
  rcases endpoint with member|outside
  · exact ⟨y,member,(D.refl y).le.trans (Nat.zero_le _),by
      unfold Deep; rw [D.refl]; have := far y member; omega⟩
  · obtain ⟨h,hh,hb⟩ := close
    refine ⟨h,hh,hb,?_⟩
    have := far h hh
    unfold Deep; rw [outside]; omega

private theorem reaches_across (C L P:Nat) (hyp:Rips.FourPoint D C) (paths:LinearPaths D A L P)
    (o u v:X) (d n:Nat) (far:∀h∈A,d≤D.d o h) (du:D.d o u≤2*d) (dv:D.d o v≤2*d)
    (left:∃h∈A,D.d u h≤d) (right:∃k∈A,D.d v k≤d)
    (ul:u∈A ∨ D.d o u=2*d) (vr:v∈A ∨ D.d o v=2*d)
    (exp:7*P*(d+1)≤2^n) (room:L+(2*C+1+n*C)≤d) : Deep D o 1 u v := by
  obtain ⟨h,hh,uh,first⟩ := connector o u far left ul (by omega : 1+2*C≤d)
  obtain ⟨k,hk,vk,last⟩ := connector o v far right vr (by omega : 1+2*C≤d)
  have dist : D.d h k≤6*d := by
    have a := D.triangle h u o
    have b := D.triangle h o v
    have c := D.triangle h v k
    rw [D.symm h u,D.symm u o] at a
    omega
  obtain ⟨w,N,w0,wN,len,inside,step⟩ := paths h hh k hk
  have middle : Deep D o (1+2*C) h k := by
    by_cases zero:N=0
    · subst N
      rw [←w0,←wN]
      unfold Deep; rw [D.refl]
      have := far (w 0) (inside 0 le_rfl); omega
    have bound := len.trans (Nat.mul_le_mul_left P (Nat.add_le_add_right dist 1))
    have short:N≤2^n := bound.trans ((by nlinarith only [Nat.zero_le (P*d),Nat.zero_le P] : P*(6*d+1)≤7*P*(d+1)).trans exp)
    rw [←w0,←wN]
    apply deep_chain C hyp o n w N (1+2*C) (Nat.pos_of_ne_zero zero) short
    intro j hj
    have l := far _ (inside j hj.le)
    have r := far _ (inside (j+1) hj)
    have e := step j hj
    unfold Deep; omega
  have front := deep_comp C hyp o u h k (1+C) (by simpa [show 1+C+C=1+2*C by omega] using first) (by simpa [show 1+C+C=1+2*C by omega] using middle)
  apply deep_comp C hyp o u k v 1 front
  unfold Deep at last ⊢
  rw [D.symm k v]
  omega

theorem uniform_quasiconvex_for_linear_paths (C L P:Nat) :
    ∃M:Nat,∀ {Y : Type} (D : Distance Y),Rips.FourPoint D C → ∀A:Set Y,LinearPaths D A L P → ∀a:Arc D,a.first∈A → a.last∈A → ∀idx≤a.n,∃h∈A,D.d (a.v idx) h≤M := by
  classical
  obtain ⟨M,spend⟩ := budget_for_detour C L (7*P)
  refine ⟨M,?_⟩
  intro Y D hyp A paths a start stop idx hi
  have existsDist (j:Nat) : ∃r:Nat,∃h∈A,D.d (a.v j) h=r := ⟨_,_,start,rfl⟩
  let depth (j:Nat) := Nat.find (existsDist j)
  have witness (j:Nat) : ∃h∈A,D.d (a.v j) h=depth j := Nat.find_spec (existsDist j)
  have minval (j:Nat) (h:Y) (hh:h∈A) : depth j≤D.d (a.v j) h := Nat.find_min' (existsDist j) ⟨h,hh,rfl⟩
  let indices := Finset.range (a.n+1)
  obtain ⟨i,iIn,most⟩ := indices.exists_max_image depth ⟨0,Finset.mem_range.mpr (by omega)⟩
  have iN : i≤a.n := Nat.le_of_lt_succ (Finset.mem_range.mp iIn)
  let d := depth i
  obtain ⟨h,hm,hd⟩ := witness idx
  refine ⟨h,hm,hd ▸ (most idx (Finset.mem_range.mpr (by omega))).trans ?_⟩
  by_contra! huge
  obtain ⟨n,exp,room⟩ := spend d huge.le
  let l := i-2*d
  let r := min a.n (i+2*d)
  have li : l ≤ i := Nat.sub_le .. 
  have ir : i ≤ r := le_min iN (by omega)
  have rn : r ≤ a.n := Nat.min_le_left .. 
  have leftDist : D.d (a.v i) (a.v l)=i-l := by rw [D.symm,a.iso l i li iN]
  have rightDist := a.iso i r ir rn
  have near (j:Nat) (hj:j≤a.n) : ∃h∈A,D.d (a.v j) h≤d := by
    obtain ⟨z,hm,val⟩ := witness j
    exact ⟨z,hm,val ▸ most j (Finset.mem_range.mpr (by omega))⟩
  have epL : a.v l∈A ∨ D.d (a.v i) (a.v l)=2*d := by
    by_cases eq:l=0
    · exact Or.inl (eq ▸ start)
    · right; rw [leftDist]; dsimp [l] at *; omega
  have epR : a.v r∈A ∨ D.d (a.v i) (a.v r)=2*d := by
    by_cases eq:r=a.n
    · exact Or.inl (eq ▸ stop)
    · right; rw [rightDist]; dsimp [r] at *; omega
  have across := reaches_across C L P hyp paths (a.v i) (a.v l) (a.v r) d n (minval i)
    (by rw [leftDist]; dsimp [l]; omega) (by rw [rightDist]; dsimp [r]; omega)
    (near l (li.trans iN)) (near r rn) epL epR exp room
  unfold Deep at across
  rw [leftDist,rightDist,a.iso l r (li.trans ir) rn] at across
  omega

theorem uniform_quasiconvex_of_linear_paths (C L P:Nat) (hyp:Rips.FourPoint D C) :
    ∃M:Nat,∀A:Set X,LinearPaths D A L P → ∀a:Arc D,a.first∈A → a.last∈A → ∀idx≤a.n,∃h∈A,D.d (a.v idx) h≤M := by
  obtain ⟨M,uniform⟩ := uniform_quasiconvex_for_linear_paths C L P
  exact ⟨M,uniform D hyp⟩

theorem quasiconvex_of_linear_paths (C L P:Nat) (hyp:Rips.FourPoint D C) (paths:LinearPaths D A L P) :
    ∃M:Nat,∀a:Arc D,a.first∈A → a.last∈A → ∀idx≤a.n,∃h∈A,D.d (a.v idx) h≤M := by
  obtain ⟨M,uniform⟩ := uniform_quasiconvex_of_linear_paths C L P hyp
  exact ⟨M,uniform A paths⟩

end WellNestedWordProblem.Geometry.Quasiconvex
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.quasiconvex_of_linear_paths
