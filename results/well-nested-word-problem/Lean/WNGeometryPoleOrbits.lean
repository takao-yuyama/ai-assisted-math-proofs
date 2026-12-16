import WNGeometryPoleStabilizer
import WNGeometryBoundaryHalfspaces

/-! Distinct translates of a rational pole pair are disjoint. Sharing
one endpoint forces a conjugacy relation on powers and identifies the
other endpoint as well. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem signed_power_move (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g a b:G) {p q:Boundary (wordDistance m) (1:G)} (inject:Function.Injective (fun z:Int=>b^z))
    (P:Shadows m (repr p) (fun n=>a^n)) (Q:Shadows m (repr q) (fun n=>b^n))
    (k:Nat) (positive:0<k) (eq:g*a^k=b^k*g) : move m C hyp g p=q := by
  let O:=wordDistance m; let u:=a^k; let v:=b^k; let s:=move m C hyp g p
  have injectV:Function.Injective (fun j:Nat=>v^j) := by
    intro i j e; have h:b^((k:Int)*i)=b^((k:Int)*j) := by simpa only [zpow_mul,zpow_natCast,v] using e
    exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt positive : (k:Int)≠0) (inject h) : (i:Int)=j)
  have transfer (n:Nat) : g*u^n=v^n*g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ u,pow_succ v,←mul_assoc,ih,mul_assoc,eq,mul_assoc]
  obtain ⟨Wp,hit⟩ := P; obtain ⟨Wq,other⟩ := Q
  have news:Shadows m (repr s) (fun n=>v^n) := by
    let E:=3*O.d 1 g+3*C
    refine ⟨E+Wp+O.d 1 g,?_⟩; intro n
    obtain ⟨i,near⟩ := hit (k*n)
    have start : O.d ((repr s).pt i) (g*(repr p).pt i)≤E := moved_track m C hyp g p i
    have mid : O.d (g*(repr p).pt i) (g*u^n)≤Wp := by
      rw [translated m g ((repr p).pt i) (u^n)]; simpa [u,←pow_mul] using near
    have endnear : O.d (g*u^n) (v^n)=O.d 1 g := by rw [transfer,O.symm]; simpa using translated m (v^n) 1 g
    exact ⟨i,(O.triangle _ (g*u^n) _).trans (Nat.add_le_add ((O.triangle ..).trans (Nat.add_le_add start mid)) endnear.le)⟩
  have old:Shadows m (repr q) (fun n=>v^n) := ⟨Wq,fun n=>by simpa [v,←pow_mul] using other (k*n)⟩
  have same:=shadow_unique m C hyp _ injectV news old
  exact (point_repr s).symm.trans ((Quotient.sound (s:=equivalence O 1) same).trans (point_repr q))

private theorem opposite_move (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g a b:G) {p q r s:Boundary (wordDistance m) (1:G)} (inject:Function.Injective (fun z:Int=>b^z))
    (positiveA:Shadows m (repr p) (fun n=>a^n)) (negativeA:Shadows m (repr q) (fun n=>a⁻¹^n))
    (positiveB:Shadows m (repr r) (fun n=>b^n)) (negativeB:Shadows m (repr s) (fun n=>b⁻¹^n))
    (sameSize:∀n,powerLength m a n=powerLength m b n) (identify:move m C hyp g p=r) :
    move m C hyp g q=s := by
  obtain ⟨k,pos,t⟩ := conjugates_powers m C hyp g a b positiveA positiveB sameSize identify
  have opposite:g*a⁻¹^k=b⁻¹^k*g := by
    rw [inv_pow,inv_pow]
    calc g*(a^k)⁻¹=(b^k)⁻¹*(b^k*g)*(a^k)⁻¹ := by group
         _=(b^k)⁻¹*(g*a^k)*(a^k)⁻¹ := by rw [t]
         _=(b^k)⁻¹*g := by group
  have inj:Function.Injective (fun z:Int=>b⁻¹^z) := by intro i j h; exact inject (by simpa using h)
  exact signed_power_move m C hyp g a⁻¹ b⁻¹ inj negativeA negativeB k pos opposite

theorem pole_pair_orbits (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} {p q:Boundary (wordDistance m) (1:G)} (inject:Function.Injective (fun z:Int=>h^z))
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n)) (g:G) :
    (boundaryAction m C hyp g) '' ({p,q}:Set _)={p,q} ∨
      Disjoint ((boundaryAction m C hyp g) '' ({p,q}:Set _)) {p,q} := by
  classical
  let f:=boundaryAction m C hyp g
  have invinj:Function.Injective (fun z:Int=>h⁻¹^z) := by intro i j e; exact inject (by simpa using e)
  have rev:Shadows m (repr p) (fun n=>(h⁻¹)⁻¹^n) := by simpa only [inv_inv] using pos
  by_cases ov:Disjoint (f '' ({p,q}:Set _)) {p,q}
  · exact Or.inr ov
  · left
    obtain ⟨w,⟨z,within,rfl⟩,target⟩ := Set.not_disjoint_iff.mp ov
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at within target
    rcases within with iz|iz <;> subst z
    · rcases target with pp|pq
      · have qq : f q=q := opposite_move m C hyp g h h inject pos neg pos neg (fun _=>rfl) pp
        change f '' ({p,q}:Set _)={p,q}; simp [pp,qq]
      · have qp : f q=p := opposite_move m C hyp g h h⁻¹ invinj pos neg neg rev (fun n=>(power_reverse m h n).symm) pq
        change f '' ({p,q}:Set _)={p,q}; simp [pq,qp,Set.pair_comm]
    · rcases target with qp|qq
      · have pq : f p=q := opposite_move m C hyp g h⁻¹ h inject neg rev pos neg (power_reverse m h) qp
        change f '' ({p,q}:Set _)={p,q}; simp [pq,qp,Set.pair_comm]
      · have pp : f p=p := opposite_move m C hyp g h⁻¹ h⁻¹ invinj neg rev neg rev (fun _=>rfl) qq
        change f '' ({p,q}:Set _)={p,q}; simp [pp,qq]

#print axioms pole_pair_orbits
end WellNestedWordProblem.Geometry.RayBoundary
