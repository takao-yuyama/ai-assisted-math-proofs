import WNGeometryBottleneck
import Mathlib.Data.Nat.Find

/-! Trim a fat geodesic triangle, retaining a designated deep point.
After minimising the sum of the three remaining side lengths, interiors
of distinct long sides lie beyond the prescribed separation. -/
namespace WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

structure Arc (D : Distance V) where
  n : Nat
  v : Nat → V
  iso : ∀ i j, i≤j → j≤n → D.d (v i) (v j)=j-i

namespace Arc
def first (a : Arc D) := a.v 0
def last (a : Arc D) := a.v a.n

def pre (a : Arc D) (i : Nat) (hi : i≤a.n) : Arc D :=
  ⟨i,a.v,fun k l hk hl => a.iso k l hk (Nat.le_trans hl hi)⟩

def post (a : Arc D) (i : Nat) (hi : i≤a.n) : Arc D :=
  ⟨a.n-i,fun k => a.v (i+k),fun k l hk hl => by rw [a.iso] <;> omega⟩

def point (D : Distance V) (v : V) : Arc D :=
  ⟨0,fun _=>v,fun i j h hj => by rw [D.refl]; omega⟩

def rev (a : Arc D) : Arc D :=
  ⟨a.n,fun k => a.v (a.n-k),fun k l hk hl => by rw [D.symm,a.iso] <;> omega⟩

@[simp] theorem pre_first (a : Arc D) (i) (hi:i≤a.n) : (a.pre i hi).first=a.first := rfl
@[simp] theorem pre_last (a : Arc D) (i) (hi:i≤a.n) : (a.pre i hi).last=a.v i := rfl
@[simp] theorem post_first (a : Arc D) (i) (hi:i≤a.n) : (a.post i hi).first=a.v i := by simp [post,first]
@[simp] theorem post_last (a : Arc D) (i) (hi:i≤a.n) : (a.post i hi).last=a.last := by
  simp [post,last,Nat.add_sub_of_le hi]
@[simp] theorem rev_first (a : Arc D) : a.rev.first=a.last := by simp [first,last,rev]
@[simp] theorem rev_last (a : Arc D) : a.rev.last=a.first := by simp [first,last,rev]
end Arc

/-- The first arc passes through the marked point x.  The other arcs
stay at least R away from x.  Three connectors have length at most K. -/
structure Core (D : Distance V) (x : V) (K R : Nat) where
  a : Arc D
  b : Arc D
  c : Arc D
  t : Nat
  ht : t≤a.n
  mark : a.v t=x
  farB : ∀i, i≤b.n → R≤D.d x (b.v i)
  farC : ∀i, i≤c.n → R≤D.d x (c.v i)
  ab : D.d a.last b.first≤K
  bc : D.d b.last c.first≤K
  ca : D.d c.last a.first≤K

variable {x : V} {K R : Nat}
def Core.mass (q : Core D x K R) := q.a.n+q.b.n+q.c.n

def Core.reverse (q : Core D x K R) : Core D x K R where
  a := q.a.rev
  b := q.c.rev
  c := q.b.rev
  t := q.a.n-q.t
  ht := Nat.sub_le .. 
  mark := by change q.a.v (q.a.n-(q.a.n-q.t))=x; rw [Nat.sub_sub_self q.ht,q.mark]
  farB i h := q.farC _ (Nat.sub_le ..)
  farC i h := q.farB _ (Nat.sub_le ..)
  ab := by simpa [D.symm q.a.first q.c.last] using q.ca
  bc := by simpa [D.symm q.c.first q.b.last] using q.bc
  ca := by simpa [D.symm q.b.first q.a.last] using q.ab

@[simp] theorem Core.mass_reverse (q : Core D x K R) : q.reverse.mass=q.mass := by
  change q.a.n+q.c.n+q.b.n=q.a.n+q.b.n+q.c.n
  omega

def Interior (a : Arc D) (i : Nat) := 0<i ∧ i<a.n

def Separate (K : Nat) (a b : Arc D) := ∀i≤a.n, ∀j≤b.n,
  Interior a i ∨ Interior b j → K<D.d (a.v i) (b.v j)

private theorem cutAB (q : Core D x K R) (i j : Nat) (hi : i≤q.a.n) (hj : j≤q.b.n)
    (hit : D.d (q.a.v i) (q.b.v j)≤K) (inside : Interior q.a i ∨ Interior q.b j) :
    ∃ u : Core D x K R, u.mass<q.mass := by
  unfold Interior at inside
  by_cases left : q.t≤i
  · let u : Core D x K R := {
      a := q.a.pre i hi
      b := q.b.post j hj
      c := q.c
      t := q.t
      ht := left
      mark := q.mark
      farB k hk := q.farB (j+k) (by change k≤q.b.n-j at hk; omega)
      farC := q.farC
      ab := by simpa using hit
      bc := by simpa using q.bc
      ca := by simpa using q.ca }
    exact ⟨u,by change i+(q.b.n-j)+q.c.n<q.a.n+q.b.n+q.c.n; omega⟩
  · let u : Core D x K R := {
      a := q.a.post i hi
      b := q.b.pre j hj
      c := Arc.point D (q.b.v j)
      t := q.t-i
      ht := Nat.sub_le_sub_right q.ht i
      mark := by change q.a.v (i+(q.t-i))=x; rw [Nat.add_sub_of_le (by omega),q.mark]
      farB k hk := q.farB k (Nat.le_trans hk hj)
      farC _ _ := q.farB j hj
      ab := by simpa using q.ab
      bc := by change D.d (q.b.v j) (q.b.v j)≤K; simp [D.refl]
      ca := by simpa [Arc.point,Arc.last,D.symm (q.b.v j) (q.a.v i)] using hit }
    exact ⟨u,by change (q.a.n-i)+j+0<q.a.n+q.b.n+q.c.n; omega⟩

private theorem cutBC (q : Core D x K R) (i j : Nat) (hi : i≤q.b.n) (hj : j≤q.c.n)
    (hit : D.d (q.b.v i) (q.c.v j)≤K) (inside : Interior q.b i ∨ Interior q.c j) :
    ∃ u : Core D x K R, u.mass<q.mass := by
  let u : Core D x K R := {
    a := q.a
    b := q.b.pre i hi
    c := q.c.post j hj
    t := q.t
    ht := q.ht
    mark := q.mark
    farB k hk := q.farB k (Nat.le_trans hk hi)
    farC k hk := q.farC (j+k) (by change k≤q.c.n-j at hk; omega)
    ab := by simpa using q.ab
    bc := by simpa using hit
    ca := by simpa using q.ca }
  unfold Interior at inside
  exact ⟨u,by change q.a.n+i+(q.c.n-j)<q.a.n+q.b.n+q.c.n; omega⟩

private theorem minimal_AB (q : Core D x K R) (minim : ∀ u : Core D x K R,q.mass≤u.mass) :
    Separate K q.a q.b := by
  intro i hi j hj ins
  apply Nat.lt_of_not_ge
  intro eq
  obtain ⟨u,ht⟩ := cutAB q i j hi hj eq ins
  exact Nat.not_lt_of_ge (minim u) ht

/-- The minimisation is over actual subsegments and connectors. Starting
with a geodesic triangle uses zero-length connectors. -/
theorem trim (seed : Core D x K R) :
    ∃ q : Core D x K R, R≤q.a.n+K ∧ Separate K q.a q.b ∧
      Separate K q.b q.c ∧ Separate K q.a q.c := by
  classical
  let S := fun n => ∃ q : Core D x K R, q.mass=n
  have h : ∃n,S n := ⟨seed.mass,seed,rfl⟩
  obtain ⟨q,val⟩ := Nat.find_spec h
  have minim (u : Core D x K R) : q.mass≤u.mass := by
    rw [val]; exact Nat.find_min' h ⟨u,rfl⟩
  refine ⟨q,?_,minimal_AB q minim,?_,?_⟩
  · have f := q.farB 0 (Nat.zero_le _)
    change R≤D.d x q.b.first at f
    have tri := D.triangle x q.a.last q.b.first
    have d : D.d x q.a.last=q.a.n-q.t := by
      exact (congrArg (fun y => D.d y q.a.last) q.mark.symm).trans (q.a.iso _ _ q.ht (Nat.le_refl _))
    have bound := q.ab
    omega
  · intro i hi j hj ins
    apply Nat.lt_of_not_ge
    intro eq
    obtain ⟨u,lt⟩ := cutBC q i j hi hj eq ins
    exact Nat.not_lt_of_ge (minim u) lt
  · have reverseMinimal (u : Core D x K R) : q.reverse.mass≤u.mass := by simpa using minim u
    have sep := minimal_AB q.reverse reverseMinimal
    intro i hi j hj ins
    have h := sep (q.a.n-i) (Nat.sub_le ..) (q.c.n-j) (Nat.sub_le ..) (by
      unfold Interior at ins ⊢
      change (0<q.a.n-i ∧ q.a.n-i<q.a.n) ∨ (0<q.c.n-j ∧ q.c.n-j<q.c.n)
      omega)
    change K<D.d (q.a.v (q.a.n-(q.a.n-i))) (q.c.v (q.c.n-(q.c.n-j))) at h
    simpa [Nat.sub_sub_self hi,Nat.sub_sub_self hj] using h

#print axioms trim
end WellNestedWordProblem.Geometry.TriangleCore
