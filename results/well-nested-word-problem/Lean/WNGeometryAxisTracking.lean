import WNGeometryAxisSpelling
import WNGeometryBrokenTracking

/-! The period is split into two geodesic links. At both parities the
two-link concatenation is geodesic because it is a cyclic rotation of the
shortest conjugate word. -/
namespace WellNestedWordProblem.Geometry.AxisSpelling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

private def phase (c u : G) : Nat→G
  | 0 => 1
  | 1 => u
  | n+2 => c*phase c u n

private theorem phase_even (c u : G) (n : Nat) : phase c u (2*n)=c^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.mul_succ]; change c*phase c u (2*n)=c^(n+1); rw [ih,pow_succ']

private theorem left_invariant (m : Marking ev) (g x y : G) :
    (wordDistance m).d (g*x) (g*y)=(wordDistance m).d x y :=
  MullerSchupp.CenterGeometry.dist_translate m.norm g x y

private theorem start_dist (m : Marking ev) (x:G) : (wordDistance m).d 1 x=m.norm.len x := by
  change m.norm.len ((1:G)⁻¹*x)=m.norm.len x; simp

private theorem offset (m : Marking ev) (x y:G) : (wordDistance m).d x (x*y)=m.norm.len y :=
  MullerSchupp.CenterGeometry.dist_offset m.norm x y

private theorem phase_metrics (m : Marking ev) (u v : G) (p q : Nat)
    (hu : m.norm.len u=p) (hv : m.norm.len v=q)
    (whole : m.norm.len (u*v)=p+q) (rotation : m.norm.len (v*u)=p+q) (n:Nat) :
    let a := phase (u*v) u
    ((wordDistance m).d (a n) (a (n+1))=p ∨ (wordDistance m).d (a n) (a (n+1))=q) ∧
      (wordDistance m).d (a n) (a (n+2))=p+q := by
  let D := wordDistance m
  induction n using Nat.twoStepInduction with
  | zero =>
    change (D.d 1 u=p ∨ _) ∧ D.d 1 ((u*v)*1)=p+q
    exact ⟨Or.inl ((start_dist m u).trans hu),by simpa [D,start_dist] using whole⟩
  | one =>
    change (_ ∨ D.d u ((u*v)*1)=q) ∧ D.d u ((u*v)*u)=p+q
    exact ⟨Or.inr (by simpa [D,offset] using hv),by simpa [D,mul_assoc,offset] using rotation⟩
  | more n ih _ =>
    simpa only [phase,left_invariant] using ih

private theorem phase_adjacent (m : Marking ev) (u v : G) (n : Nat) :
    let p := phase (u*v) u
    (wordDistance m).d (p n) (p (n+1))+(wordDistance m).d (p (n+1)) (p (n+2)) = m.norm.len u+m.norm.len v := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change (wordDistance m).d 1 u+(wordDistance m).d u ((u*v)*1)=_
    simp [start_dist,offset]
  | one =>
    change (wordDistance m).d u ((u*v)*1)+(wordDistance m).d ((u*v)*1) ((u*v)*u)=_
    simp [offset,add_comm]
  | more n ih _ => simpa only [phase,left_invariant] using ih

private theorem phase_near (m : Marking ev) (u v : G) (n : Nat) :
    ∃ k : Int,(wordDistance m).d (phase (u*v) u n) ((u*v)^k)≤m.norm.len u := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,by simp [phase,(wordDistance m).refl]⟩
  | one => exact ⟨0,by simp [phase,(wordDistance m).symm u 1,start_dist]⟩
  | more n ih _ =>
    obtain ⟨k,h⟩ := ih
    refine ⟨1+k,?_⟩
    rw [zpow_add,zpow_one]; change (wordDistance m).d ((u*v)*phase (u*v) u n) ((u*v)*(u*v)^k)≤_
    rw [left_invariant]; exact h

/-- For a sufficiently long shortest cyclic conjugate word, every ordinary
geodesic from the identity to a positive power stays within a fixed
distance of its cyclic subgroup. -/
theorem track_rotations (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (w : List T) (large : 10*C+10<w.length)
    (rotate : ∀ u v,w=u++v → (v++u).length=m.norm.len (read ev (v++u))) :
    ∀ n (a : Arc (wordDistance m)),a.first=1 → a.last=(read ev w)^n →
      ∀i≤a.n,∃z:Int,(wordDistance m).d (a.v i) ((read ev w)^z)≤3*w.length+3*C := by
  let D := wordDistance m
  let s := w.take (w.length/2)
  let t := w.drop (w.length/2)
  let u := read ev s
  let v := read ev t
  have split : w=s++t := (List.take_append_drop ..).symm
  have ec : read ev w=u*v := by rw [split,read_append]; rfl
  have size : w.length=s.length+t.length := by rw [split,List.length_append]
  have whole : m.norm.len (u*v)=s.length+t.length := by
    have e := rotate [] w (by simp)
    simpa [ec,size] using e.symm
  have alt : m.norm.len (v*u)=s.length+t.length := by
    have e := rotate s t split
    change m.norm.len (GroupLaw.mul v u)=_
    simpa [read_append,u,v,add_comm] using e.symm
  have sub := m.norm.mult u v
  change m.norm.len (u*v)≤m.norm.len u+m.norm.len v at sub
  have hs := m.read_le s
  have ht := m.read_le t
  change m.norm.len u ≤s.length at hs
  change m.norm.len v ≤t.length at ht
  have hu : m.norm.len u=s.length := by omega
  have hv : m.norm.len v=t.length := by omega
  have sp : s.length=w.length/2 := by simp [s,Nat.min_eq_left (Nat.div_le_self ..)]
  let f := phase (u*v) u
  have metrics := phase_metrics m u v s.length t.length hu hv whole alt
  have adjacent (n:Nat) : D.d (f n) (f (n+1))+D.d (f (n+1)) (f (n+2))=w.length := by
    have e := phase_adjacent m u v n
    change D.d (f n) (f (n+1))+D.d (f (n+1)) (f (n+2))=m.norm.len u+m.norm.len v at e
    rwa [hu,hv,←size] at e
  intro n a a0 a1 i hi
  let b := fun _ : Nat => 0
  have turns : Corners D f b (2*n) := by
    intro j _
    have e := (metrics j).2
    change D.d (f j) (f (j+2))=s.length+t.length at e
    rw [adjacent j,e]; dsimp [b]; omega
  have gaps : Gaps D C f b (2*n) := by
    intro j _
    dsimp [b]
    rcases (metrics j).1 with p|p <;> change D.d (f j) (f (j+1))=_ at p <;> omega
  have step (j) (hj:j<2*n) : D.d (f j) (f (j+1))≤w.length := by
    rcases (metrics j).1 with p|p <;> change D.d (f j) (f (j+1))=_ at p <;> omega
  have endp : f (2*n)=a.last := by rw [a1,ec]; exact phase_even (u*v) u n
  obtain ⟨j,hj,dist⟩ := tracks C hyp a f b (2*n) w.length 0 a0.symm endp step (by simp [b]) turns gaps i hi
  obtain ⟨z,zdist⟩ := phase_near m u v j
  refine ⟨z,?_⟩
  rw [ec]
  have tri := D.triangle (a.v i) (f j) ((u*v)^z)
  change D.d (a.v i) (f j)≤_ at dist
  change D.d (f j) ((u*v)^z)≤m.norm.len u at zdist
  change D.d (a.v i) ((u*v)^z)≤_
  omega

#print axioms track_rotations
end WellNestedWordProblem.Geometry.AxisSpelling
