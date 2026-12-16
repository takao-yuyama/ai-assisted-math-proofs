import WNBoundaryHeightPole
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore Filter
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def HighWalk {X:Type} (D:Distance X) (b:X→Int) (A:Nat) :=
  WalkIn (fun u v=>D.d u v≤1) (fun u=>-(A:Int)≤b u)

theorem high_reverse {X:Type} {D:Distance X} {b:X→Int} {A:Nat} {x y:X} (w:HighWalk D b A x y) :
    HighWalk D b A y x := w.reverse (fun u v h=>by rw [D.symm v u]; exact h)

theorem high_connector (m:Marking ev) (b:G→Int) (A:Nat)
    (lip:∀u v:G,b u-b v≤((wordDistance m).d u v:Int)) {x y:G}
    (margin:((wordDistance m).d x y:Int)-(A:Int)≤b x) : HighWalk (wordDistance m) b A x y := by
  let O := wordDistance m
  obtain ⟨a,start,finish,len⟩ := OrdinaryHyperbolicity.geodesic m x y
  rw [←start,←finish]
  apply walk_range a.v (Nat.zero_le _)
  · intro i _ hi
    have dist := a.from_first i hi; rw [start] at dist
    have h := lip x (a.v i)
    rw [dist] at h
    change a.n=O.d x y at len
    change (O.d x y:Int)-(A:Int)≤b x at margin
    omega
  · intro i _ hi
    change O.d (a.v i) (a.v (i+1))≤1
    rw [a.iso i (i+1) (by omega) (by omega)]; omega

def ReachesRay {X:Type} (D:Distance X) {o:X} (b:X→Int) (A:Nat) (x:X) (p:Boundary D o) :=
  ∃N:Nat,∀j≥N,HighWalk D b A x ((repr p).pt j)

private theorem high_tail {X:Type} (D:Distance X) {o:X} (s:Ray D o) (b:X→Int) (A k:Nat)
    (safe:∀i≥k,-(A:Int)≤b (s.pt i)) (j:Nat) (hj:k≤j) : HighWalk D b A (s.pt k) (s.pt j) := by
  apply walk_range s.pt hj (fun i hi _=>safe i hi)
  intro i _ _
  rw [s.iso i (i+1) (by omega)]; omega

private theorem attaches_iff {X:Type} (D:Distance X) {o:X} (b:X→Int) (A:Nat) (x:X) (p:Boundary D o)
    (k:Nat) (safe:∀i≥k,-(A:Int)≤b ((repr p).pt i)) :
    ReachesRay D b A x p ↔ HighWalk D b A x ((repr p).pt k) := by
  constructor
  · rintro ⟨N,yes⟩
    exact (yes (max N k) (Nat.le_max_left ..)).trans
      (high_reverse (high_tail D (repr p) b A k safe _ (Nat.le_max_right ..)))
  · exact fun h=>⟨k,fun j hj=>h.trans (high_tail D (repr p) b A k safe j hj)⟩

/-- The component of a sufficiently long ray tail is locally constant on
the complement of the pole. The comparison uses a single synchronous
time for two nearby boundary points. -/
theorem reaches_locally_constant (m:Marking ev) (C A:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (b:G→Int) (lip:∀u v:G,b u-b v≤((wordDistance m).d u v:Int)) (r:Ray (wordDistance m) (1:G))
    (up:∀(s:Ray (wordDistance m) (1:G)) (t j:Nat),t≤j → 2*C<(wordDistance m).d (r.pt t) (s.pt t) →
      (j:Int)-2*t<b (s.pt j))
    (x:G) (p:Boundary (wordDistance m) (1:G)) (ne:p≠point r) :
    ∃k:Nat,∀q,Close p q k → (ReachesRay (wordDistance m) b A x p ↔ ReachesRay (wordDistance m) b A x q) := by
  classical
  let O := wordDistance m
  have apart : ∃t:Nat,4*C<O.d (r.pt t) ((repr p).pt t) := by
    by_contra! fail
    have same : Same r (repr p) := ⟨4*C,fail⟩
    exact ne ((point_repr p).symm.trans (Quotient.sound (s:=equivalence O 1) same).symm)
  obtain ⟨t,far⟩ := apart
  let k := 2*t+2*C+1
  refine ⟨k,?_⟩
  intro q close
  have tk:t≤k := by dsimp [k]; omega
  have near_t := synchronized C hyp (repr p) (repr q) t (both_mono tk close)
  have near_k := synchronized C hyp (repr p) (repr q) k close
  have tri := O.triangle (r.pt t) ((repr q).pt t) ((repr p).pt t)
  rw [O.symm ((repr q).pt t) ((repr p).pt t)] at tri
  change O.d _ _≤2*C at near_t near_k
  have high {s:Ray O (1:G)} (sep:2*C<O.d (r.pt t) (s.pt t)) (i:Nat) (hi:k ≤ i) : (2*C:Int)≤b (s.pt i) := by
    have h := up s t i (tk.trans hi) sep
    dsimp [k] at hi; omega
  have hp := high (s:=repr p) (by omega)
  have hq := high (s:=repr q) (by omega)
  rw [attaches_iff _ _ _ _ p k (fun i h=>by have u:=hp i h; omega),
      attaches_iff _ _ _ _ q k (fun i h=>by have u:=hq i h; omega)]
  have bridge := high_connector m b A lip (x:=(repr p).pt k) (y:=(repr q).pt k) (by
    have u:=hp k le_rfl; change (O.d _ _:Int)-(A:Int)≤_; omega)
  exact ⟨fun h=>h.trans bridge,fun h=>h.trans (high_reverse bridge)⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.reaches_locally_constant
