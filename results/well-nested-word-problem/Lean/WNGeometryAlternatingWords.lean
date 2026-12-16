import WNGeometryCombinationMidpoints

/-! A cyclically reduced alternating product is nontrivial after passing
to a single sufficiently deep finite-index peripheral subgroup. The
proof uses ordinary word lengths and works with torsion in H and J. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

def bases (j h : Nat→G) : Nat→G
  | 0 => 1
  | i+1 => bases j h i * j i * h i

private theorem offset_length (m : Marking ev) (s t:G) : (wordDistance m).d s (s*t)=m.norm.len t :=
  MullerSchupp.CenterGeometry.dist_offset m.norm s t

private theorem distance_of_step (m : Marking ev) {x y k:G} (eq:y=x*k) :
    (wordDistance m).d x y=m.norm.len k := eq ▸ offset_length m x k

/-- Midpoints of the successive long J links form a path whose distance
from its initial vertex increases strictly at every step. -/
theorem alternating_conditions (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (K Q : Nat) (j h l r : Nat→G)
    (split : ∀i,j i=l i*r i)
    (straight : ∀i,m.norm.len (l i)+m.norm.len (r i)≤m.norm.len (j i)+2*Q)
    (deepL : ∀i,K+2*Q+4*C+10≤m.norm.len (l i))
    (deepR : ∀i,K+2*Q+4*C+10≤m.norm.len (r i))
    (mix : ∀i,m.norm.len (r i)+m.norm.len (h i)+m.norm.len (l (i+1)) ≤
      m.norm.len (r i*h i*l (i+1))+K)
    (n : Nat) :
    let o := fun i => bases j h i*l i
    let b := fun _ : Nat => 2*Q+2*C
    Corners (wordDistance m) o b n ∧ Gaps (wordDistance m) C o b n := by
  let D := wordDistance m
  let x := bases j h
  let o := fun i => x i*l i
  let y := fun i => x i*j i
  let b := fun _ : Nat => 2*Q+2*C
  have ord (i) : x (i+1)=x i*j i*h i := rfl
  have xy (i) : y i=x i*j i := rfl
  have ox (i) : x (i+1)=o i*(r i*h i) := by dsimp [o]; rw [ord,split]; group
  have yo (i) : y i=o i*r i := by dsimp [y,o]; rw [split]; group
  have oy (i) : o (i+1)=y i*(h i*l (i+1)) := by dsimp [o,y]; rw [ord]; group
  have oo (i) : o (i+1)=o i*(r i*h i*l (i+1)) := by dsimp only [o]; rw [ord,split]; group
  have length (i) : D.d (o i) (o (i+1))=m.norm.len (r i*h i*l (i+1)) := distance_of_step m (oo i)
  have wide (i) : 2*(2*Q+2*C)+3*C<2*D.d (o i) (o (i+1)) := by
    rw [length]; have := mix i; have := deepR i; have := deepL (i+1); omega
  have turns : Corners D o b n := by
    intro i _
    let k := i+1
    have a : D.d (o k) (x k)=m.norm.len (l k) := by rw [D.symm]; exact offset_length m _ _
    have c : D.d (o k) (y k)=m.norm.len (r k) := distance_of_step m (yo k)
    have small : D.d (o k) (x k)+D.d (o k) (y k)≤D.d (x k) (y k)+2*Q := by
      rw [a,c,distance_of_step m (xy k)]; exact straight k
    have incoming : D.d (o i) (x k)+D.d (o k) (x k)≤D.d (o k) (o i)+K := by
      rw [distance_of_step m (ox i),a,D.symm (o k) (o i),length i]
      have e := m.norm.mult (r i) (h i)
      change m.norm.len (r i*h i)≤_ at e
      have z := mix i
      dsimp [k]; omega
    have outgoing : D.d (o (k+1)) (y k)+D.d (o k) (y k)≤D.d (o k) (o (k+1))+K := by
      rw [D.symm (o (k+1)) (y k),distance_of_step m (oy k),c,length k]
      have e := m.norm.mult (h k) (l (k+1))
      change m.norm.len (h k*l (k+1))≤_ at e
      have z := mix k
      omega
    have left : K+2*Q+2*C<2*D.d (o k) (x k) := by rw [a]; have := deepL k; omega
    have right : K+2*Q+2*C<2*D.d (o k) (y k) := by rw [c]; have := deepR k; omega
    have angle := relay C (2*Q) K hyp (o k) (x k) (y k) (o i) (o (k+1)) small incoming outgoing left right
    rw [D.symm (o k) (o i)] at angle
    change D.d (o i) (o k)+D.d (o k) (o (k+1))≤D.d (o i) (o (k+1))+(2*Q+2*C)
    change D.d (o i) (o k)+D.d (o k) (o (k+1))≤D.d (o i) (o (k+1))+2*Q+2*C at angle
    omega
  have gaps : Gaps D C o b n := by
    intro i _; dsimp [b]; have := wide i; omega
  exact ⟨turns,gaps⟩

theorem alternating_escape (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (K Q : Nat) (j h l r : Nat→G)
    (split : ∀i,j i=l i*r i)
    (straight : ∀i,m.norm.len (l i)+m.norm.len (r i)≤m.norm.len (j i)+2*Q)
    (deepL : ∀i,K+2*Q+4*C+10≤m.norm.len (l i))
    (deepR : ∀i,K+2*Q+4*C+10≤m.norm.len (r i))
    (mix : ∀i,m.norm.len (r i)+m.norm.len (h i)+m.norm.len (l (i+1)) ≤
      m.norm.len (r i*h i*l (i+1))+K)
    (n : Nat) :
    n≤(wordDistance m).d (bases j h 0*l 0) (bases j h n*l n) := by
  let D := wordDistance m
  let o := fun i => bases j h i*l i
  let b := fun _ : Nat => 2*Q+2*C
  obtain ⟨turns,gaps⟩ := alternating_conditions m C hyp K Q j h l r split straight deepL deepR mix n
  have wide (i) (hi:i<n) : 2*(2*Q+2*C)+3*C<2*D.d (o i) (o (i+1)) := by
    have e := gaps i hi
    change (2*Q+2*C)+(2*Q+2*C)+3*C<2*D.d (o i) (o (i+1)) at e
    omega
  have grows (i) (lt:i<n) : D.d (o 0) (o i)<D.d (o 0) (o (i+1)) := by
    have p := prefix_bound C hyp o b n turns gaps i lt
    have w := wide i lt
    change D.d (o 0) (o i)+D.d (o i) (o (i+1))≤D.d (o 0) (o (i+1))+(2*Q+2*C)+C at p
    omega
  have upto (k) (hk:k≤n) : k≤D.d (o 0) (o k) := by
    induction k with
    | zero => omega
    | succ k ih => have := ih (by omega); have := grows k (by omega); omega
  exact upto n (le_refl _)

/-- Quantitative normal-form test for any cyclically alternating list.
All syllables are given as actual group elements. -/
theorem cyclic_normal_form (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J : Subgroup G) [Finite (H⊓J : Subgroup G)] {P Q : Nat}
    (qh : IsQuasiconvex m H P) (qj : IsQuasiconvex m J Q)
    (malnormal : ∀ h, h∉J → Finite (J⊓J.map (MulAut.conj h).toMonoidHom : Subgroup G)) :
    ∃R,∀(j h : Nat→G) (n : Nat),0<n → (∀i<n,j i∈J ∧ R≤m.norm.len (j i)) →
      (∀i<n,h i∈H ∧ h i∉J) → bases j h n≠1 := by
  classical
  obtain ⟨K,mix⟩ := double_junction m C hyp H J qh qj malnormal
  let slope := K+2*Q+4*C+10
  let R := 2*(slope+Q)+2
  refine ⟨R,?_⟩
  intro j h n pos deep middle contrary
  let u := fun k => j (k%n)
  let v := fun k => h (k%n)
  have prop (k) : ∃a∈J,∃b∈J,u k=a*b ∧ slope≤m.norm.len a ∧ slope≤m.norm.len b ∧
        m.norm.len a+m.norm.len b≤m.norm.len (u k)+2*Q := by
    have h := deep (k%n) (Nat.mod_lt _ pos)
    obtain ⟨l,hl,r,hr,eq,ls,rs,s⟩ := split_long m J qj (u k) h.1
    have d : 2*(slope+Q)+2≤m.norm.len (u k) := h.2
    exact ⟨l,hl,r,hr,eq,by omega,by omega,s⟩
  choose l hl r hr eq left right straight using prop
  let l' := fun k => l (k%n)
  let r' := fun k => r (k%n)
  have sp (k) : u k=l' k*r' k := by simpa [l',r',u] using eq (k%n)
  have st (k) : m.norm.len (l' k)+m.norm.len (r' k)≤m.norm.len (u k)+2*Q := by simpa [l',r',u] using straight (k%n)
  have mix' (k) : m.norm.len (r' k)+m.norm.len (v k)+m.norm.len (l' (k+1))≤m.norm.len (r' k*v k*l' (k+1))+K :=
    mix _ (middle _ (Nat.mod_lt k pos)).1 (middle _ (Nat.mod_lt k pos)).2 _ (hr _) _ (hl _)
  have path := alternating_escape m C hyp K Q u v l' r' sp st (fun i => left _) (fun i => right _) mix' n
  have same (k) (hk:k≤n) : bases u v k=bases j h k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [bases,ih (by omega),u,v,Nat.mod_eq_of_lt (show k<n by omega)]
  rw [same n (le_refl _),contrary] at path
  have z : n≤0 := by simpa [bases,l',(wordDistance m).refl] using path
  omega

#print axioms cyclic_normal_form
end WellNestedWordProblem.Geometry.Quasiconvex
