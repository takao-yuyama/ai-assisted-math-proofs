import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopmentMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCoordinateHull

/-! The gate image of one convex carrier in another lies uniformly
near the other carrier or has small diameter by the four-point
inequality. A gate stays in any convex side met by both its source
and the target carrier. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V : Type}

def Convex (D : Distance V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ m, D.d x m+D.d m y = D.d x y → m ∈ S

def Gate (D : Distance V) (S : Set V) (x p : V) : Prop :=
  p ∈ S ∧ ∀ z ∈ S, D.d x z = D.d x p+D.d p z

def Gated (D : Distance V) (S : Set V) : Prop := ∀ x, ∃ p, Gate D S x p

def projection (D : Distance V) (A B : Set V) : Set V :=
  {p | ∃ b ∈ B, Gate D A b p}

variable {D : Distance V} {A B : Set V}

theorem gated_of_medians (median : ∀ x y z : V, ∃ m,
    D.d x m+D.d m y = D.d x y ∧ D.d y m+D.d m z = D.d y z ∧
      D.d z m+D.d m x = D.d z x)
    (contains : A.Nonempty) (convex : Convex D A) : Gated D A := by
  classical
  intro x
  obtain ⟨a,ha⟩ := contains
  obtain ⟨r,⟨p,hp,eq⟩,least⟩ := Nat.findX (p := fun n => ∃ u ∈ A, D.d x u = n) ⟨_,a,ha,rfl⟩
  refine ⟨p,hp,fun z hz => ?_⟩
  obtain ⟨m,first,second,third⟩ := median x p z
  have inside := convex p hp z hz m second
  have lower : r ≤ D.d x m := by
    by_contra! less
    exact least _ less ⟨m,inside,rfl⟩
  have zero : D.d m p = 0 := by
    have same := D.symm m p
    omega
  rw [D.symm z m,D.symm m x,D.symm z x] at third
  rw [D.symm p m,zero,zero_add] at second
  omega

theorem gate_preserves_convex_side {S : Set V} (convex : Convex D S) {x p y : V}
    (gate : Gate D A x p) (inside : y ∈ A) (source : x ∈ S) (target : y ∈ S) : p ∈ S :=
  convex x source y target p (gate.2 y inside).symm

private theorem nearest_is_gate (gated : Gated D A) {x a : V} (inside : a ∈ A)
    (close : ∀ y ∈ A, D.d x a ≤ D.d x y) : Gate D A x a := by
  obtain ⟨p,hp,gate⟩ := gated x
  have gap := gate a inside
  have zero : D.d p a = 0 := by
    have bound := close p hp
    omega
  refine ⟨inside,fun z hz => ?_⟩
  have le₁ := D.triangle a p z
  have le₂ := D.triangle p a z
  rw [D.symm a p,zero,zero_add] at le₁
  rw [zero,zero_add] at le₂
  have read := gate z hz
  omega

private theorem bridge_distance (gateA : Gated D A) (gateB : Gated D B)
    {a b x p q : V} {r : Nat} (a_mem : a ∈ A) (b_mem : b ∈ B)
    (length : D.d a b = r) (min : ∀ u ∈ A, ∀ v ∈ B, r ≤ D.d u v)
    (x_mem : x ∈ B) (proj : Gate D A x p) (back : Gate D B p q) :
    D.d p q = r := by
  have ba : Gate D A b a :=
    nearest_is_gate gateA a_mem (fun u hu => by rw [D.symm b a,length,D.symm b u]; exact min u hu b b_mem)
  have ab : Gate D B a b :=
    nearest_is_gate gateB b_mem (fun v hv => by rw [length]; exact min a a_mem v hv)
  have xa := proj.2 a a_mem
  have ax := ab.2 x x_mem
  have px := back.2 x x_mem
  have pb := back.2 b b_mem
  have bp := ba.2 p proj.1
  have tri := D.triangle b q x
  have near := min p proj.1 q back.1
  rw [D.symm x a,D.symm x p,D.symm p a] at xa
  rw [D.symm b p,D.symm b a] at bp
  rw [D.symm b q] at tri
  omega

theorem bounded_projection (C M : ℕ) (hyper : Rips.FourPoint D C) (overlap : OverlapBound D A B C M)
    (nonA : A.Nonempty) (nonB : B.Nonempty) (gateA : Gated D A) (gateB : Gated D B) :
    ∀ p ∈ projection D A B, ∀ p' ∈ projection D A B, D.d p p' ≤ max C M := by
  classical
  obtain ⟨a₀,ha₀⟩ := nonA
  obtain ⟨b₀,hb₀⟩ := nonB
  obtain ⟨r,⟨a,ha,b,hb,len⟩,minimal⟩ := Nat.findX (p := fun n => ∃ a ∈ A, ∃ b ∈ B, D.d a b = n)
    ⟨_,a₀,ha₀,b₀,hb₀,rfl⟩
  have min (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) : r ≤ D.d u v := by
    by_contra! small
    exact minimal _ small ⟨u,hu,v,hv,rfl⟩
  intro p hp p' hp'
  obtain ⟨x,hx,at_p⟩ := hp
  obtain ⟨x',hx',at_p'⟩ := hp'
  obtain ⟨q,at_q⟩ := gateB p
  obtain ⟨q',at_q'⟩ := gateB p'
  have pq := bridge_distance gateA gateB ha hb len min hx at_p at_q
  have pq' := bridge_distance gateA gateB ha hb len min hx' at_p' at_q'
  by_cases near : r ≤ C
  · have here {u v : V} (hu : u ∈ A) (hv : v ∈ B) (length : D.d u v = r) :
        u ∈ Superconvex.neighborhood D A C ∩ Superconvex.neighborhood D B C :=
      ⟨⟨u,hu,by rw [D.refl]; exact Nat.zero_le _⟩,⟨v,hv,length.trans_le near⟩⟩
    exact (overlap p (here at_p.1 at_q.1 pq) p' (here at_p'.1 at_q'.1 pq')).trans (le_max_right _ _)
  have from_q : Gate D A q p :=
    nearest_is_gate gateA at_p.1 (fun u hu => by rw [D.symm q p,pq,D.symm q u]; exact min u hu q at_q.1)
  have from_q' : Gate D A q' p' :=
    nearest_is_gate gateA at_p'.1 (fun u hu => by rw [D.symm q' p',pq',D.symm q' u]; exact min u hu q' at_q'.1)
  have cross := from_q'.2 p at_p.1
  have cross' := from_q.2 p' at_p'.1
  have level := at_q.2 q' at_q'.1
  have four := hyper p q' p' q
  rw [D.symm q' p,D.symm q' p',pq',D.symm p' p] at cross
  rw [D.symm q p',D.symm q p,pq] at cross'
  have parallel : D.d q q' = D.d p p' := by omega
  rw [D.symm q' q,parallel,cross,cross',pq,pq'] at four
  by_contra! too_far
  have far : C < D.d p p' := (le_max_left _ _).trans_lt too_far
  rcases le_total r (D.d p p') with h | h
  · rw [max_eq_left (by omega : r+r ≤ D.d p p'+D.d p p')] at four
    omega
  · rw [max_eq_right (by omega : D.d p p'+D.d p p' ≤ r+r)] at four
    omega

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull

theorem convex_sites_gated {L U : Type} [Finite U] {E : L → L → Prop}
    (X : Local E U) (o : U) (S : Set (sites X o)) (nonempty : S.Nonempty)
    (convex : Convex (metric X o) S) : Gated (metric X o) S := by
  apply gated_of_medians _ nonempty convex
  intro x y z
  obtain ⟨m,xz,xy,yz⟩ := median_exists E z.val x.val y.val
  have comm (a b : Artin E) : dist E a b = dist E b a := (wordMetric E).symm a b
  have between : interval E x.val m y.val := by
    change dist E x.val m+dist E m y.val = dist E x.val y.val
    rw [comm x.val m,comm x.val y.val]
    exact xy
  let mid : sites X o := ⟨m,metric_convex X o x.property y.property between⟩
  refine ⟨mid,between,?_,?_⟩
  · change dist E y.val m+dist E m z.val = dist E y.val z.val
    rw [comm y.val m,Nat.add_comm]
    exact yz
  · change dist E z.val m+dist E m x.val = dist E z.val x.val
    rw [comm z.val m,comm z.val x.val,Nat.add_comm]
    exact xz

end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.bounded_projection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.convex_sites_gated
