import WNGeometryMultiband
import WNGeometryNorthSouth

/-! A translate identifying two power-orbit endpoints conjugates
nonzero powers. Synchronous displacement forces the conjugated
differences into a single finite ordinary ball. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem conjugates_powers (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (x a b:G) {p q:Boundary (wordDistance m) (1:G)}
    (first:Shadows m (repr p) (fun n=>a^n)) (second:Shadows m (repr q) (fun n=>b^n))
    (radii:∀n,powerLength m a n=powerLength m b n) (identifies:move m C hyp x p=q) :
    ∃k:Nat,0<k ∧ x*a^k=b^k*x := by
  classical
  let O := wordDistance m; let r:=repr p; let s:=repr q
  obtain ⟨P,pa⟩ := shadow_at_radius m r _ first
  obtain ⟨Q,qb⟩ := shadow_at_radius m s _ second
  let B:=3*O.d 1 x+3*C
  let d (n:Nat):G := (b^n)⁻¹*x*a^n
  have small (n:Nat) : O.d 1 (d n)≤P+B+Q := by
    let t:=powerLength m a n
    have hitA : O.d (x*a^n) (x*r.pt t)≤P := by rw [translated m x (a^n) (r.pt t),O.symm]; exact pa n
    have hitB : O.d (s.pt t) (b^n)≤Q := by dsimp [t]; rw [radii]; exact qb n
    have mid : O.d (x*r.pt t) (s.pt t)≤B := by
      rw [O.symm]; have val:=moved_track m C hyp x p t; rw [identifies] at val; exact val
    have translate : O.d 1 (d n)=O.d (b^n) (x*a^n) := by
      simpa [d,mul_assoc] using translated m (b^n)⁻¹ (b^n) (x*a^n)
    rw [translate,O.symm]
    exact (O.triangle _ (s.pt t) _).trans (Nat.add_le_add ((O.triangle ..).trans (Nat.add_le_add hitA mid)) hitB)
  let ball := MullerSchupp.Treewidth.finiteBall m 1 (P+B+Q)
  let tab (n:Nat) : {g:G // g∈ball} := ⟨d n,MullerSchupp.Treewidth.contains_ball m 1 _ _ (small n)⟩
  have no:¬Function.Injective tab := fun inject=>Finite.false (Finite.of_injective tab inject)
  unfold Function.Injective at no; push Not at no
  obtain ⟨i,j,eq,diff⟩ := no
  have f (n:Nat) : x*a^n=b^n*d n := by simp [d,mul_assoc]
  have derive {i j:Nat} (less:i<j) (same:d i=d j) : ∃k:Nat,0<k ∧ x*a^k=b^k*x := by
    let k:=j-i; have index : k+i=j := by dsimp [k]; omega
    refine ⟨k,by dsimp [k]; omega,?_⟩
    apply mul_right_cancel (b:=a^i)
    calc x*a^k*a^i=x*a^j := by rw [mul_assoc,←pow_add,index]
         _=b^j*d j := f j
         _=b^k*(b^i*d i) := by rw [←same,←mul_assoc (b^k) (b^i) (d i),←pow_add,index]
         _=b^k*x*a^i := by rw [←f i,mul_assoc]
  rcases Nat.lt_or_gt_of_ne diff with l|r
  · exact derive l (congrArg Subtype.val eq)
  · exact derive r (congrArg Subtype.val eq.symm)

theorem fixes_power_iff (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {a:G} (inj:Function.Injective (fun z:Int=>a^z)) {p:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>a^n)) (g:G) :
    move m C hyp g p=p ↔ ∃k:Nat,0<k ∧ g*a^k=a^k*g := by
  constructor
  · exact conjugates_powers m C hyp g a a pos pos (fun _=>rfl)
  · rintro ⟨k,positive,commute⟩
    let O:=wordDistance m; let h:=a^k; let q:=move m C hyp g p
    have hi:Function.Injective (fun z:Int=>h^z) := by
      intro i j eq
      have e:a^((k:Int)*i)=a^((k:Int)*j) := by simpa only [zpow_mul,zpow_natCast] using eq
      exact (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt positive : (k:Int)≠0)) (inj e)
    have hpos : Shadows m (repr p) (fun n=>h^n) := by
      obtain ⟨W,w⟩ := pos; exact ⟨W,fun n=>by simpa [h,←pow_mul] using w (k*n)⟩
    obtain ⟨W,w⟩ := hpos
    let B:=3*O.d 1 g+3*C
    have other : Shadows m (repr q) (fun n=>h^n) := by
      refine ⟨B+W+O.d 1 g,?_⟩; intro n
      obtain ⟨i,near⟩ := w n
      have atP : O.d ((repr q).pt i) (g*(repr p).pt i)≤B := moved_track m C hyp g p i
      have matchR : O.d (g*(repr p).pt i) (g*h^n)≤W := by rw [translated m g ((repr p).pt i) (h^n)]; exact near
      have commuteN:g*h^n=h^n*g := (show Commute g h from commute).pow_right n
      have d:O.d (g*h^n) (h^n)=O.d 1 g := by rw [commuteN,O.symm]; simpa using translated m (h^n) 1 g
      exact ⟨i,(O.triangle _ (g*h^n) _).trans
        (Nat.add_le_add ((O.triangle ..).trans (Nat.add_le_add atP matchR)) d.le)⟩
    have inject : Function.Injective (fun n:Nat=>h^n) := by intro i j e; exact_mod_cast (hi (by simpa using e) : (i:Int)=j)
    have same:=shadow_unique m C hyp _ inject other ⟨W,w⟩
    exact (point_repr q).symm.trans ((Quotient.sound (s:=equivalence O 1) same).trans (point_repr p))

#print axioms fixes_power_iff
end WellNestedWordProblem.Geometry.RayBoundary
