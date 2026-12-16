import WNGeometryTriangleTrimming
import WNGeometryOrdinaryIntegral

/-! Integrating on the trimmed geodesic hexagon. A Lipschitz tent
function supported close to the longest side gives a lower bound for
its boundary integral that contradicts a linear upper bound. -/
namespace WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

namespace Arc
private theorem near_ex (a : Arc D) (z:V) : ∃ k, ∃ i≤a.n, D.d z (a.v i)=k :=
  ⟨_,0,Nat.zero_le _,rfl⟩

noncomputable def near (a : Arc D) (z : V) : Nat := by classical exact Nat.find (near_ex a z)

theorem near_spec (a : Arc D) (z:V) : ∃ i≤a.n, D.d z (a.v i)=a.near z := by
  classical exact Nat.find_spec (near_ex a z)

theorem near_le (a : Arc D) (z:V) (i : Nat) (hi:i≤a.n) : a.near z≤D.d z (a.v i) := by
  classical exact Nat.find_min' (near_ex a z) ⟨i,hi,rfl⟩

theorem near_triangle (a : Arc D) (y z:V) : a.near y≤D.d y z+a.near z := by
  obtain ⟨i,hi,e⟩ := a.near_spec z
  rw [←e]
  exact (a.near_le y i hi).trans (D.triangle y z _)

theorem near_self (a : Arc D) (i : Nat) (hi:i≤a.n) : a.near (a.v i)=0 := by
  have h := a.near_le (a.v i) i hi
  rw [D.refl] at h; omega
end Arc

def Lipschitz (D : Distance V) (f : V→Int) := ∀x y, |f y-f x|≤D.d x y

def Height (a : Arc D) (x:V) : Int := D.d a.first x
noncomputable def Tent (K : Nat) (a : Arc D) (x:V) : Int := (K-a.near x : Nat)

theorem height_lipschitz (a : Arc D) : Lipschitz D (Height a) := by
  intro x y
  have p:=D.triangle a.first x y
  have q:=D.triangle a.first y x
  rw [D.symm y x] at q
  unfold Height; rw [abs_le]; omega

theorem tent_lipschitz (a : Arc D) (K : Nat) : Lipschitz D (Tent K a) := by
  intro x y
  have p:=a.near_triangle x y
  have q:=a.near_triangle y x
  rw [D.symm y x] at q
  unfold Tent; rw [abs_le]; omega

private theorem tent_range (a : Arc D) (K : Nat) (x:V) : 0≤Tent K a x ∧ Tent K a x≤K := by
  unfold Tent; omega

private theorem tent_far (a b : Arc D) (K : Nat) (h : Separate K a b)
    (j : Nat) (hj : Interior b j) : Tent K a (b.v j)=0 := by
  obtain ⟨i,hi,e⟩ := a.near_spec (b.v j)
  have p := h i hi j (Nat.le_of_lt hj.2) (.inr hj)
  rw [D.symm] at e
  unfold Tent; omega

def traversal (a : Arc D) (f g : V→Int) : Nat → Int
  | 0 => 0
  | n+1 => traversal a f g n + (g (a.v n)+g (a.v (n+1)))*(f (a.v (n+1))-f (a.v n))

def charge (a : Arc D) (f g : V→Int) := traversal a f g a.n

private theorem target_charge (a : Arc D) (K : Nat) : charge a (Height a) (Tent K a)=2*K*a.n := by
  have v (i : Nat) (h : i≤a.n) : Height a (a.v i)=(i:Int) := by
    unfold Height Arc.first; rw [a.iso 0 i (by omega) h]; simp
  have g (i : Nat) (h : i≤a.n) : Tent K a (a.v i)=(K:Int) := by
    simp [Tent,a.near_self i h]
  have p (n : Nat) (h : n≤a.n) : traversal a (Height a) (Tent K a) n=2*K*n := by
    induction n with
    | zero => simp [traversal]
    | succ n ih =>
      have hn : n≤a.n := by omega
      rw [traversal,ih hn,g n hn,g (n+1) h,v n hn,v (n+1) h]
      push_cast
      ring
  exact p a.n (le_refl _)

private theorem edge_abs (a : Arc D) (f g : V→Int) (hf : Lipschitz D f)
    (non : ∀z, 0≤g z) (n : Nat) (h : n+1≤a.n) :
    |(g (a.v n)+g (a.v (n+1)))*(f (a.v (n+1))-f (a.v n))|≤g (a.v n)+g (a.v (n+1)) := by
  have ch := hf (a.v n) (a.v (n+1))
  rw [a.iso n (n+1) (by omega) h,Nat.add_sub_cancel_left] at ch
  rw [abs_mul,abs_of_nonneg (add_nonneg (non _) (non _))]
  simpa using mul_le_mul_of_nonneg_left ch (add_nonneg (non _) (non _))

private theorem short_charge (a : Arc D) (f g : V→Int) (K:Nat) (hf : Lipschitz D f)
    (hr : ∀z,0≤g z ∧ g z≤K) : |charge a f g|≤2*K*a.n := by
  have p (n : Nat) (h : n≤a.n) : |traversal a f g n|≤2*K*n := by
    induction n with
    | zero => simp [traversal]
    | succ n ih =>
      rw [traversal]
      have q := abs_add_le (traversal a f g n) ((g (a.v n)+g (a.v (n+1)))*(f (a.v (n+1))-f (a.v n)))
      have e := edge_abs a f g hf (fun z => (hr z).1) n h
      have old := ih (by omega)
      have s := (hr (a.v n)).2
      have t := (hr (a.v (n+1))).2
      push_cast
      linarith
  exact p a.n (le_refl _)

private theorem interior_charge (a : Arc D) (f g : V→Int) (K:Nat) (hf : Lipschitz D f)
    (hr : ∀z,0≤g z ∧ g z≤K) (vanish : ∀i, Interior a i → g (a.v i)=0) :
    |charge a f g|≤2*K := by
  have p (n : Nat) (h : n≤a.n) : |traversal a f g n|≤g (a.v 0)+g (a.v n) := by
    induction n with
    | zero => simp [traversal]; exact (hr _).1
    | succ n ih =>
      rw [traversal]
      have e := edge_abs a f g hf (fun z => (hr z).1) n h
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simpa [traversal] using e
      · have z := vanish n ⟨hn,by omega⟩
        have old := ih (by omega)
        have total := abs_add_le (traversal a f g n) ((g (a.v n)+g (a.v (n+1)))*(f (a.v (n+1))-f (a.v n)))
        linarith
  have done := p a.n (le_refl _)
  unfold charge
  linarith [(hr (a.v 0)).2,(hr (a.v a.n)).2]

/-- The condition uses only geodesic polygons with six explicitly named sides. -/
def PolygonEstimate (D : Distance V) (C : Nat) := ∀f g, Lipschitz D f → Lipschitz D g →
  ∀ a u b v c w : Arc D, a.last=u.first → u.last=b.first → b.last=v.first →
  v.last=c.first → c.last=w.first → w.last=a.first →
  |charge a f g+charge u f g+charge b f g+charge v f g+charge c f g+charge w f g|≤
    C*((a.n:Int)+u.n+b.n+v.n+c.n+w.n)

def Geodesic (D : Distance V) := ∀x y, ∃ a : Arc D, a.first=x ∧ a.last=y ∧ a.n=D.d x y

private theorem range_impossible {C K m : Int} (c : 0≤C) (k : K=10*(C+1)) (long : 10*K≤m)
    (ineq : 2*K*m-6*K*K-4*K ≤ C*(3*m+3*K)) : False := by
  have nz : 0<K := by omega
  have pos : 0<m := by omega
  have p : 6*K*K+4*K≤K*m := calc
    _ ≤ K*(10*K) := by nlinarith [mul_nonneg nz.le (show 0≤K-1 by omega)]
    _ ≤ K*m := mul_le_mul_of_nonneg_left long nz.le
  have u : C*(3*m+3*K)≤6*C*m := calc
    _ ≤C*(6*m) := mul_le_mul_of_nonneg_left (by omega) c
    _ =_ := by ring
  have s := mul_lt_mul_of_pos_right (show 6*C<K by omega) pos
  linarith

private theorem longest_contradiction (geo : Geodesic D) {C K : Nat} (eq : K=10*(C+1))
    (est : PolygonEstimate D C) (a b c : Arc D) (long : 10*K≤a.n) (ba : b.n≤a.n) (ca : c.n≤a.n)
    (ab : D.d a.last b.first≤K) (bc : D.d b.last c.first≤K) (cb : D.d c.last a.first≤K)
    (hab : Separate K a b) (hac : Separate K a c) : False := by
  obtain ⟨u,u1,u2,ulen⟩ := geo a.last b.first
  obtain ⟨v,v1,v2,vlen⟩ := geo b.last c.first
  obtain ⟨w,w1,w2,wlen⟩ := geo c.last a.first
  let f := Height a
  let g := Tent K a
  have hf := height_lipschitz a
  have hr := tent_range a K
  have norm := est f g hf (tent_lipschitz a K) a u b v c w u1.symm u2 v1.symm v2 w1.symm w2
  have p := target_charge a K
  have h1 := short_charge u f g K hf hr
  have h2 := short_charge v f g K hf hr
  have h3 := short_charge w f g K hf hr
  have s1 := interior_charge b f g K hf hr (tent_far a b K hab)
  have s2 := interior_charge c f g K hf hr (tent_far a c K hac)
  have un : (u.n:Int)≤K := by exact_mod_cast ulen ▸ ab
  have vn : (v.n:Int)≤K := by exact_mod_cast vlen ▸ bc
  have wn : (w.n:Int)≤K := by exact_mod_cast wlen ▸ cb
  have ip := le_abs_self (charge a f g+charge u f g+charge b f g+charge v f g+charge c f g+charge w f g)
  have len : (a.n:Int)+u.n+b.n+v.n+c.n+w.n ≤ 3*a.n+3*K := by
    have bn : (b.n:Int)≤a.n := by exact_mod_cast ba
    have cn : (c.n:Int)≤a.n := by exact_mod_cast ca
    linarith
  have bounded := mul_le_mul_of_nonneg_left len (show (0:Int)≤C by positivity)
  have bounds (s:Int) (h: s≤K) : 2*(K:Int)*s≤2*K*K :=
    mul_le_mul_of_nonneg_left h (by positivity)
  rw [abs_le] at h1 h2 h3 s1 s2
  change charge a f g=2*K*a.n at p
  apply range_impossible (C:=C) (K:=K) (m:=a.n) (by positivity) (by exact_mod_cast eq) (by exact_mod_cast long)
  linarith [bounds _ un,bounds _ vn,bounds _ wn]

private theorem separate_swap {a b : Arc D} {K : Nat} (s : Separate K a b) : Separate K b a := by
  intro i hi j hj h
  rw [D.symm]
  exact s j hj i hi h.symm

/-- Linear integral bound implies uniform slimness. Input a triangle
with short connectors and an interior point R from the opposite sides. -/
theorem uniform_slim (geo : Geodesic D) (C : Nat) (est : PolygonEstimate D C)
    (x : V) (seed : Core D x (10*(C+1)) (120*(C+1))) : False := by
  let K := 10*(C+1)
  obtain ⟨q,l,ab,bc,ac⟩ := trim seed
  have long : 10*K≤q.a.n := by dsimp [K]; omega
  by_cases h : q.b.n≤q.a.n
  · by_cases j : q.c.n≤q.a.n
    · exact longest_contradiction geo rfl est q.a q.b q.c long h j q.ab q.bc q.ca ab ac
    · have t : q.a.n≤q.c.n := by omega
      exact longest_contradiction geo rfl est q.c q.a q.b (long.trans t) t (h.trans t) q.ca q.ab q.bc
        (separate_swap ac) (separate_swap bc)
  · have t : q.a.n≤q.b.n := by omega
    by_cases j : q.c.n≤q.b.n
    · exact longest_contradiction geo rfl est q.b q.c q.a (long.trans t) j t q.bc q.ca q.ab bc (separate_swap ab)
    · have s : q.b.n≤q.c.n := by omega
      exact longest_contradiction geo rfl est q.c q.a q.b ((long.trans t).trans s) (t.trans s) s q.ca q.ab q.bc
        (separate_swap ac) (separate_swap bc)

#print axioms uniform_slim
end WellNestedWordProblem.Geometry.TriangleCore
