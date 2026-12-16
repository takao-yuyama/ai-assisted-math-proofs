import MarkedShorteningTree

/-! From the signed endpoint matching in §7 to a quantitative bottleneck
in the relative metric. Ordinary and relative edges have separate roles. -/
namespace WellNestedWordProblem.Geometry
open WellNestedWordProblem.MarkedShorteningTree

variable {V : Type}

/-- A finite edge path all of whose vertices have the prescribed property.
The endpoint condition also applies to the empty path. -/
inductive WalkIn {X : Type} (edge : X → X → Prop) (inside : X → Prop) : X → X → Prop
  | nil {x} : inside x → WalkIn edge inside x x
  | snoc {x y z} : WalkIn edge inside x y → edge y z → inside z → WalkIn edge inside x z

theorem WalkIn.trans {E : V → V → Prop} {A : V → Prop} {x y z : V}
    (p : WalkIn E A x y) (q : WalkIn E A y z) : WalkIn E A x z := by
  induction q with
  | nil => exact p
  | snoc _ step stop ih => exact .snoc ih step stop

theorem WalkIn.first {E : V → V → Prop} {A : V → Prop} {x y : V}
    (p : WalkIn E A x y) : A x := by induction p <;> assumption

theorem WalkIn.last {E : V → V → Prop} {A : V → Prop} {x y : V}
    (p : WalkIn E A x y) : A y := by cases p <;> assumption

theorem WalkIn.map {X : Type} {E : V → V → Prop} {F : X → X → Prop}
    {A : V → Prop} {B : X → Prop} (f : V → X) (inside : ∀ x, A x → B (f x))
    (edge : ∀ x y, E x y → F (f x) (f y)) {x y}
    (p : WalkIn E A x y) : WalkIn F B (f x) (f y) := by
  induction p with
  | nil hx => exact .nil (inside _ hx)
  | snoc _ e h ih => exact .snoc ih (edge _ _ e) (inside _ h)

structure Distance (V : Type) where
  d : V → V → Nat
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- Heights count marked elementary edges traversed from the start. -/
def CountEdge (E : V → V → Prop) (u v : V × Nat) : Prop :=
  E u.1 v.1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1)

def displacement (e : (V × Nat) × (V × Nat)) : Int := (e.1.2 : Int) - e.2.2

/-- Consequence of matching external component endpoints in a derivation:
the signed height changes represent the marked mass modulo the whole loop.
The number of children and the number of terminal occurrences per rule are
bounded by `b` and `a`; `k` bounds the number of matched pairs.
Quantifying over all allowed sets of lifted vertices permits choosing the
actual positions visited by a particular marked path. -/
def MarkedPolygonLaw (E : V → V → Prop) (D : Distance V) (a b k K : Nat) : Prop :=
  ∀ (x : V) (N : Nat) (A : V × Nat → Prop),
    WalkIn (CountEdge E) A (x,0) (x,N) →
    ∃ t : Tree Unit a b, mass t = N ∧ ∀ u, Below u t →
      ∃ arcs : List ((V × Nat) × (V × Nat)),
        arcs.length ≤ k ∧
        (∀ e ∈ arcs, A e.1 ∧ A e.2 ∧ D.d e.1.1 e.2.1 ≤ K) ∧
        ∃ z : Int, (mass u : Int) = (arcs.map displacement).sum + z * (N : Int)

private def CloseMod (N H : Nat) (x : Int) : Prop :=
  ∃ q : Int, -(H : Int) ≤ x - q * (N : Int) ∧ x - q * (N : Int) ≤ H

private theorem close_add {N A B : Nat} {x y : Int}
    (h : CloseMod N A x) (j : CloseMod N B y) : CloseMod N (A+B) (x+y) := by
  obtain ⟨p,pl,pu⟩ := h
  obtain ⟨q,ql,qu⟩ := j
  refine ⟨p+q,?_⟩
  rw [Int.add_mul]
  simp only [Int.natCast_add]
  omega

private theorem close_list {X : Type} {N H : Nat} (w : X → Int) (s : List X)
    (localBound : ∀ e ∈ s, CloseMod N H (w e)) :
    CloseMod N (s.length * H) (s.map w).sum := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons e tail ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    rw [Nat.add_comm]
    exact close_add (localBound e (by simp)) (ih fun x hx => localBound x (by simp [hx]))

private theorem small_mass_impossible {N l m H : Nat} (low : H < m) (up : m + H < N)
    (hw : CloseMod N l (m:Int)) (small : l ≤ H) : False := by
  obtain ⟨q,lo,hi⟩ := hw
  by_cases neg : q ≤ 0
  · have h := Int.mul_nonpos_of_nonpos_of_nonneg neg (Int.natCast_nonneg N)
    omega
  · have h := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ q by omega) (Int.natCast_nonneg N)
    rw [Int.one_mul] at h
    omega

private theorem incompatible {a b k K H N : Nat} {E : V → V → Prop} {D : Distance V}
    (law : MarkedPolygonLaw E D a b k K) {A : V × Nat → Prop} {x : V}
    (p : WalkIn (CountEdge E) A (x,0) (x,N))
    (short : ∀ v w : V × Nat, A v → A w → D.d v.1 w.1 ≤ K →
      CloseMod N H ((v.2:Int)-w.2))
    (size : a + b*(k*H) + k*H < N) : False := by
  obtain ⟨t,mt,parts⟩ := law x N A p
  have big : k*H < mass t := by omega
  obtain ⟨u,hu,above,below⟩ := first_crossing t (k*H) big
  obtain ⟨s,lengths,pairs,z,totals⟩ := parts u hu
  have rep := close_list (N:=N) (H:=H) displacement s (by
    intro e he
    have hh := pairs e he
    exact short e.1 e.2 hh.1 hh.2.1 hh.2.2)
  obtain ⟨q,ql,qu⟩ := rep
  apply small_mass_impossible (N:=N) above (by omega) (l:=s.length*H) _ (Nat.mul_le_mul_right H lengths)
  refine ⟨q+z, ?_⟩
  rw [totals, Int.add_mul]
  omega

/-- A relative edge expands to a nonempty path of ordinary edges.
Every vertex before the last step stays in a uniform ball at the source.
For a peripheral edge, each prefix between successive subgroup generators
is in its peripheral coset, and each generator has a bounded spelling. -/
def EdgeExpansion (E R : V → V → Prop) (D : Distance V) (C : Nat) : Prop :=
  ∀ x y, R x y → ∃ tail, WalkIn E (fun v => D.d x v ≤ C) x tail ∧ E tail y

private def height (m r i : Nat) := min (i - (m-r)) (2*r)

private theorem height_step (m r i : Nat) :
    height m r (i+1) = height m r i ∨ height m r (i+1) = height m r i + 1 := by
  unfold height
  omega

/-- Vertices on an expanded geodesic are close to a recorded unexpanded
vertex with the same count. Vertices on the return path have final height. -/
private def Corridor (D : Distance V) (g : Nat → V) (L m r C K : Nat)
    (v : V × Nat) : Prop :=
  (∃ i, i ≤ L ∧ D.d (g i) v.1 ≤ C ∧ v.2 = height m r i) ∨
    (v.2 = 2*r ∧ r+C+K < D.d (g m) v.1)

private theorem corridor_geodesic {E R : V → V → Prop} {D : Distance V}
    {C : Nat} (expand : EdgeExpansion E R D C)
    (g : Nat → V) (L m r K : Nat) (step : ∀ i, i<L → R (g i) (g (i+1)))
    (j : Nat) (hj : j≤L) :
    WalkIn (CountEdge E) (Corridor D g L m r C K)
      (g 0,height m r 0) (g j,height m r j) := by
  induction j with
  | zero =>
    exact .nil (.inl ⟨0, by omega, by change D.d _ _ ≤ C; rw [D.refl]; exact Nat.zero_le C, rfl⟩)
  | succ j ih =>
    obtain ⟨tail,walk,last⟩ := expand _ _ (step j (by omega))
    have lifted := walk.map (fun v => (v,height m r j))
      (B := Corridor D g L m r C K)
      (F := CountEdge E)
      (fun v hv => .inl ⟨j, by omega,hv,rfl⟩) (fun x y e => ⟨e,.inl rfl⟩)
    exact .snoc ((ih (by omega)).trans lifted)
      ⟨last,height_step m r j⟩
      (.inl ⟨j+1,hj,by change D.d _ _ ≤ C; rw [D.refl]; exact Nat.zero_le C,rfl⟩)

private theorem corridor_return {E R : V → V → Prop} {D : Distance V}
    {C : Nat} (expand : EdgeExpansion E R D C) (g : Nat → V) (L m r K : Nat)
    {x y : V} (p : WalkIn R (fun v => r+2*C+K < D.d (g m) v) x y) :
    WalkIn (CountEdge E) (Corridor D g L m r C K) (x,2*r) (y,2*r) := by
  induction p with
  | nil far => exact .nil (.inr ⟨rfl,by dsimp at *; omega⟩)
  | @snoc y z p edge far ih =>
    obtain ⟨tail,walk,last⟩ := expand y z edge
    have source := p.last
    have lifted := walk.map (fun v => (v,2*r)) (B := Corridor D g L m r C K)
      (F := CountEdge E) (by
        intro v hv
        right
        refine ⟨rfl,?_⟩
        have tr := D.triangle (g m) v y
        rw [D.symm v y] at tr
        dsimp at *
        omega) (fun x y e => ⟨e,.inl rfl⟩)
    exact .snoc (ih.trans lifted) ⟨last,.inl rfl⟩ (.inr ⟨rfl,by dsimp at *; omega⟩)

private theorem corridor_short {D : Distance V} {g : Nat → V} {L m r C K : Nat}
    (mr : r≤m) (ml : m≤L)
    (geod : ∀ i j, i≤j → j≤L → D.d (g i) (g j) = j-i)
    (v w : V × Nat) (hv : Corridor D g L m r C K v) (hw : Corridor D g L m r C K w)
    (near : D.d v.1 w.1 ≤ K) : CloseMod (2*r) (K+2*C) ((v.2:Int)-w.2) := by
  have mixed : ∀ (u z : V × Nat) (i : Nat), i≤L → D.d (g i) u.1 ≤ C →
      u.2 = height m r i → z.2 = 2*r → r+C+K < D.d (g m) z.1 → D.d u.1 z.1 ≤ K →
      u.2 = 0 ∨ u.2 = 2*r := by
    intro u z i hi anchor ht _ far close
    by_cases boundary : u.2=0 ∨ u.2=2*r
    · exact boundary
    · have inRange : m-r < i ∧ i < m+r := by unfold height at ht; omega
      have within : D.d (g m) (g i) ≤ r := by
        by_cases before : m≤i
        · rw [geod m i before hi]; omega
        · rw [D.symm,geod i m (by omega) ml]; omega
      have tr := D.triangle (g m) (g i) u.1
      have tr' := D.triangle (g m) u.1 z.1
      omega
  rcases hv with ⟨i,hi,iv,vi⟩ | ⟨vi,farV⟩ <;>
    rcases hw with ⟨j,hj,jw,wj⟩ | ⟨wj,farW⟩
  · have edgeDist : D.d (g i) (g j) ≤ K+2*C := by
      have first := D.triangle (g i) v.1 w.1
      have second := D.triangle (g i) w.1 (g j)
      rw [D.symm w.1 (g j)] at second
      omega
    refine ⟨0, ?_⟩
    rcases Nat.le_total i j with order | order
    · rw [geod i j order hj] at edgeDist
      unfold height at vi wj; simp only [Int.zero_mul,Int.sub_zero]; omega
    · rw [D.symm,geod j i order hi] at edgeDist
      unfold height at vi wj; simp only [Int.zero_mul,Int.sub_zero]; omega
  · rcases mixed v w i hi iv vi wj farW near with zero | full
    · exact ⟨-1,by simp [zero,wj] <;> omega⟩
    · exact ⟨0,by simp [full,wj] <;> omega⟩
  · rw [D.symm] at near
    rcases mixed w v j hj jw wj vi farV near with zero | full
    · exact ⟨1,by simp [zero,vi] <;> omega⟩
    · exact ⟨0,by simp [full,vi] <;> omega⟩
  · exact ⟨0,by simp [vi,wj] <;> omega⟩

/-- Every return path between the endpoints of a relative geodesic meets a
uniform ball at *any* prescribed geodesic vertex. Hence in particular it
meets the ball at a midpoint. The bound is independent of either path. -/
theorem bottleneck_of_endpoint_matching {E R : V → V → Prop} {D : Distance V}
    {a b k K C : Nat} (law : MarkedPolygonLaw E D a b k K)
    (expand : EdgeExpansion E R D C) :
    ∃ B : Nat, ∀ (g : Nat → V) (L m : Nat), m≤L →
      (∀ i, i<L → R (g i) (g (i+1))) →
      (∀ i j, i≤j → j≤L → D.d (g i) (g j) = j-i) →
      ¬ WalkIn R (fun x => B < D.d (g m) x) (g L) (g 0) := by
  let H := K+2*C
  let r := a + b*(k*H) + k*H + 1
  refine ⟨r+2*C+K,?_⟩
  intro g L m ml step geod bypass
  have endpoints := bypass.first
  have endpoints' := bypass.last
  change r+2*C+K < D.d (g m) (g L) at endpoints
  change r+2*C+K < D.d (g m) (g 0) at endpoints'
  rw [geod m L ml (by omega)] at endpoints
  rw [D.symm,geod 0 m (by omega) ml] at endpoints'
  have mr : r≤m := by omega
  have left : height m r 0 = 0 := by unfold height; omega
  have right : height m r L = 2*r := by unfold height; omega
  have forward := corridor_geodesic expand g L m r K step L (by omega)
  rw [left,right] at forward
  have loop := forward.trans (corridor_return expand g L m r K bypass)
  exact incompatible (H:=H) law loop (corridor_short mr ml geod) (by dsimp [r]; omega)

#print axioms bottleneck_of_endpoint_matching
end WellNestedWordProblem.Geometry
