import CenterGeometry

/-! Effective rational slopes for cyclic word length. Only an affine lower
bound is used, so the real-valued Fekete limit is unnecessary in the grid. -/
namespace MullerSchupp.CenterGeometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.PathGrowth (WordLength)
open MullerSchupp.ParentCosets (pow)
open MullerSchupp.CyclicWeightCoordinates (zpow)
variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

private theorem minimum_of {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ r, P r ∧ ∀ m, P m → r ≤ m := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m < n, P m
    · obtain ⟨m,hm,hp⟩ := earlier
      exact ih m hm hp
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_gt (fun lt => earlier ⟨m,lt,hm⟩)⟩

theorem pow_length (w : WordLength G) (z : G) (n : Nat) :
    w.len (pow z n) ≤ w.len z * n := by
  induction n with
  | zero => simp [pow,w.unit]
  | succ n ih =>
    have e := w.mult (pow z n) z
    rw [pow,Nat.mul_succ]; omega

/-- The additive intercept of the distortion bound disappears on taking
multiples. This version can be applied directly to the marked-tree estimate. -/
theorem distortion_homogeneous (w : WordLength G) (z : G) {C K : Nat}
    (bound : ∀ n, n ≤ K + C*w.len (pow z n)) (n : Nat) : n ≤ C*w.len (pow z n) := by
  apply Classical.byContradiction
  intro bad
  have enlarged := bound (n*(K+1))
  rw [← MullerSchupp.ParentCosets.pow_mul] at enlarged
  have short := Nat.mul_le_mul_left C (pow_length w (pow z n) (K+1))
  have lower := Nat.mul_le_mul_right (K+1) (show C*w.len (pow z n)+1 ≤ n by omega)
  rw [Nat.add_mul,Nat.one_mul] at lower
  rw [← Nat.mul_assoc] at short
  omega

/-- For every precision K, find a slope P/D with P≥K whose scaled
error on the n-th central power is at most B+|n|, uniformly for all n. -/
theorem slope_from_distortion (w : WordLength G) (z : G) {C I : Nat}
    (linear : ∀ n, n ≤ I+C*w.len (pow z n)) (K : Nat) :
    ∃ P D B : Nat, K ≤ P ∧ SlopeAt w z P D B := by
  let f (n : Nat) := w.len (pow z n)
  let D := K*C
  let bucket (n : Nat) := D*f n/n
  let attains (r : Nat) := ∃ n, 0<n ∧ bucket n=r
  obtain ⟨P,⟨N,hN,hit⟩,least⟩ := minimum_of (P := attains) (bucket 1) ⟨1,by decide,rfl⟩
  have floor (n : Nat) (hn : 0<n) : P*n ≤ D*f n :=
    (Nat.le_div_iff_mul_le hn).mp (least (bucket n) ⟨n,hn,rfl⟩)
  have lowerP : K ≤ P := by
    rw [← hit]; apply (Nat.le_div_iff_mul_le hN).mpr
    simpa only [D,Nat.mul_assoc,f] using Nat.mul_le_mul_left K (distortion_homogeneous w z linear N)
  have ceiling : D*f N ≤ (P+1)*N := by
    have e := Nat.lt_mul_div_succ (D*f N) hN
    change D * f N < N * (bucket N+1) at e
    rw [hit,Nat.mul_comm N (P+1)] at e
    omega
  let B := D*(w.len z * N)
  have estimate (n : Nat) : Near (B+n) (D*f n) (P*n) := by
    have down : P*n ≤ D*f n := by cases n with
      | zero => simp
      | succ n => exact floor _ (by omega)
    have decomp := Nat.div_add_mod n N
    let k := n/N
    let r := n%N
    have split : n=N*k+r := decomp.symm
    have left : f (N*k) ≤ f N * k := by simpa only [f,← MullerSchupp.ParentCosets.pow_mul] using pow_length w (pow z N) k
    have right : f r ≤ w.len z*N := Nat.le_trans (pow_length w z r) (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.mod_lt n hN)))
    have raw : f n ≤ f (N*k) + f r := by
      simpa only [f,← MullerSchupp.ParentCosets.pow_add,← split] using w.mult (pow z (N*k)) (pow z r)
    have full := Nat.mul_le_mul_left D (Nat.le_trans raw (Nat.add_le_add left right))
    have scaled := Nat.mul_le_mul_right k ceiling
    have horiz := Nat.mul_le_mul_left (P+1) (show N*k≤n by omega)
    rw [Nat.mul_add,← Nat.mul_assoc] at full
    rw [Nat.mul_assoc (P+1)] at scaled
    have upper : (P+1)*(N*k) ≤ P*n+n := by simpa only [Nat.add_mul,Nat.one_mul] using horiz
    change D*f n ≤ D*f N*k+B at full
    constructor <;> omega
  refine ⟨P,D,B,lowerP,?_⟩
  intro j
  cases j with
  | ofNat n => exact estimate n
  | negSucc n =>
    simpa [zpow,MullerSchupp.ParentCosets.pow_inv,w.inverse,f] using estimate (n+1)

/-- A pair of integer scales that makes the two axis errors strictly
smaller than one coarse cell. The slope and intercept do not depend on Y. -/
theorem select_grid_scales (w : WordLength G) (z : G) {C I : Nat}
    (linear : ∀ n, n ≤ I+C*w.len (pow z n)) (n E : Nat) :
    ∃ X Y P D B : Nat, E < X ∧ 0 < Y ∧ SlopeAt w z P D B ∧
      D*E + 2*(D*(n*X)+B+n*Y) < P*Y := by
  obtain ⟨P,D,B,lower,slope⟩ := slope_from_distortion w z linear (2*n+1)
  let X := E+1
  let A := D*E + 2*(D*(n*X)+B)
  let Y := A+1
  have pos : 0<Y := by simp [Y]
  refine ⟨X,Y,P,D,B,by simp [X],pos,slope,?_⟩
  have room := Nat.mul_le_mul_right Y lower
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at room
  rw [Nat.mul_add]
  change D*E+ (2*(D*(n*X)+B)+2*(n*Y)) < P*Y
  have cutoff : D*E+2*(D*(n*X)+B) < Y := by simp [Y,A]
  omega

theorem conjugate_lengths (w : WordLength G) (g a : G) :
    Near (2*w.len g) (w.len (MullerSchupp.ParentCosets.conj g a)) (w.len a) := by
  have upper (s x : G) : w.len (MullerSchupp.ParentCosets.conj s x) ≤ w.len x+2*w.len s := by
    have e := w.mult (s ⋆ x) (ι s)
    rw [w.inverse] at e
    have f := w.mult s x
    change w.len (s ⋆ x ⋆ ι s) ≤ _
    omega
  have lower := upper (ι g) (MullerSchupp.ParentCosets.conj g a)
  rw [← MullerSchupp.ParentCosets.conj_comp,GroupLaw.inv_mul,MullerSchupp.ParentCosets.one_conj,w.inverse] at lower
  exact ⟨upper g a,lower⟩

/-- An undistorted cyclic subgroup has no unequal positive exponents
among conjugate powers, including a conjugacy which reverses orientation. -/
theorem conjugate_exponents (w : WordLength G) (z : G) {C I : Nat}
    (linear : ∀ n, n ≤ I+C*w.len (pow z n)) {m n : Nat} {g : G}
    (related : MullerSchupp.ParentCosets.UpToInv (pow z m) (pow (MullerSchupp.ParentCosets.conj g z) n)) : m=n := by
  obtain ⟨P,D,B,hP,slope⟩ := slope_from_distortion w z linear (m+n+1)
  let k := D*(2*w.len g)+2*B+1
  have lengths (j : Nat) : Near (B+j) (D*w.len (pow z j)) (P*j) := slope (j : Int)
  have compare : Near (2*w.len g) (w.len (pow z (m*k))) (w.len (pow z (n*k))) := by
    have h := conjugate_lengths w g (pow z (n*k))
    rw [MullerSchupp.ParentCosets.conj_pow,← MullerSchupp.ParentCosets.pow_mul (MullerSchupp.ParentCosets.conj g z),← MullerSchupp.ParentCosets.pow_mul z m] at *
    rcases related with same | rev
    · simpa only [same] using h
    · simpa only [rev,MullerSchupp.ParentCosets.pow_inv,w.inverse] using h
  have near := ((lengths (m*k)).symm.trans (compare.scale D)).trans (lengths (n*k))
  have slopeMargin := Nat.mul_le_mul_right k hP
  have gap {a b : Nat} (lt : b<a) : P*(b*k)+P*k ≤ P*(a*k) := by
    have h := Nat.mul_le_mul_left P (Nat.mul_le_mul_right k (show b+1≤a by omega))
    simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_add] using h
  have margin : (m+n)*k+k ≤ P*k := by simpa only [Nat.add_mul,Nat.one_mul] using slopeMargin
  rw [Nat.add_mul] at margin
  have constant : D*(2*w.len g)+2*B < k := by simp [k]
  obtain ⟨first,second⟩ := near
  by_cases le : m≤n
  · by_cases eq : m=n
    · exact eq
    · have impossible := gap (show m<n by omega); omega
  · have impossible := gap (show n<m by omega); omega

end MullerSchupp.CenterGeometry
