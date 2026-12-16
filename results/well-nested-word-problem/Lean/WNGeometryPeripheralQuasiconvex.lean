import WNGeometryAxisTracking
import WNGeometryAlmostMalnormal
import WNGeometryQuasiconvexTransport

/-! Quasiconvexity of the full peripheral family in the ordinary Cayley
graph, including its conjugates. -/
namespace WellNestedWordProblem.Geometry.PeripheralQuasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative
open WellNestedWordProblem.Geometry.Electric (peripheralSubgroup HyperbolicallyEmbedded)
open WellNestedWordProblem.Geometry.AxisSpelling
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
attribute [local instance] Electric.Combing.toGroup

private theorem cyclic (m : Marking ev) (c : G) (Q : Nat)
    (track : ∀n:Nat,∀ a : Arc (wordDistance m),a.first=1 → a.last=c^n →
      ∀i≤a.n,∃z:Int,(wordDistance m).d (a.v i) (c^z)≤Q) :
    SetConvex (wordDistance m) (Set.range (fun k:Int => c^k)) Q := by
  let D := wordDistance m
  have ordered (a : Arc D) (s t:Int) (h:s≤t) (a0:a.first=c^s) (a1:a.last=c^t)
      (i:Nat) (hi:i≤a.n) : ∃k:Int,D.d (a.v i) (c^k)≤Q := by
    let b := translateArc m (c^(-s)) a
    have b0 : b.first=1 := by change c^(-s)*a.first=1; rw [a0,zpow_neg,inv_mul_cancel]
    have b1 : b.last=c^(t-s).toNat := by
      change c^(-s)*a.last=_
      rw [a1,←zpow_add,←zpow_natCast,Int.toNat_of_nonneg (by omega)]
      congr 1; omega
    obtain ⟨k,near⟩ := track (t-s).toNat b b0 b1 i hi
    have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (c^s) (b.v i) (c^k)
    change D.d (c^s*(c^(-s)*a.v i)) (c^s*c^k)=D.d (b.v i) (c^k) at eq
    rw [zpow_neg,mul_inv_cancel_left,←zpow_add] at eq
    exact ⟨s+k,by rw [eq]; exact near⟩
  intro a h0 h1 i hi
  obtain ⟨s,es⟩ := h0
  obtain ⟨t,et⟩ := h1
  by_cases st : s≤t
  · obtain ⟨k,h⟩ := ordered a s t st es.symm et.symm i hi
    exact ⟨c^k,⟨k,rfl⟩,h⟩
  · have j : a.n-i≤a.rev.n := Nat.sub_le ..
    obtain ⟨k,h⟩ := ordered a.rev t s (by omega) (by simpa using et.symm) (by simpa using es.symm) (a.n-i) j
    exact ⟨c^k,⟨k,rfl⟩,by simpa [Arc.rev,Nat.sub_sub_self hi,D] using h⟩

private theorem sum_bound (xs : List Nat) (k:Nat) (h:k∈xs) : k≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have := ih h; simp; omega

/-- A conjugate of a cyclic subgroup conjugated back by left translation
is coarsely the axis of the original power. Finite residues and division
of the exponent give a uniform Hausdorff bound to the entire peripheral. -/
private theorem axis_distance (m : Marking ev) (P : Presentation A) (j:J)
    (ha : A.gen (A.base j)∈peripheralSubgroup P j) (n : Nat) (pos : 0<n) (g c:G)
    (ec : c=g*A.gen (A.base j)^n*g⁻¹) :
    ∃R, let S := (g⁻¹*·) '' Set.range (fun z:Int => c^z)
        (∀h∈peripheralSubgroup P j,∃s∈S,(wordDistance m).d h s≤R) ∧
        (∀s∈S,∃h∈peripheralSubgroup P j,(wordDistance m).d s h≤R) := by
  let a := A.gen (A.base j)
  let D := wordDistance m
  let lengths := (P.reps j).flatMap (fun r => (List.range n).map (fun d => m.norm.len (g*a^d*r)))
  let B := max lengths.sum (m.norm.len g)
  have pt (k:Int) : g⁻¹*c^k=a^((n:Int)*k)*g⁻¹ := by
    have e : c=(MulAut.conj g) (a^n) := ec
    rw [e,←map_zpow]
    change g⁻¹*(g*(a^n)^k*g⁻¹)=_
    rw [←zpow_natCast,←zpow_mul]; group
  refine ⟨B,?_,?_⟩
  · intro h hh
    obtain ⟨f,r,hr,t,he⟩ := P.spell j h hh
    let z := sign f (t:Int)
    change h = MullerSchupp.CyclicWeightCoordinates.zpow a z * r at he
    rw [Electric.Combing.integerPower] at he
    let k := z/(n:Int)
    let d := (z%(n:Int)).toNat
    have nz : (0:Int)<n := by exact_mod_cast pos
    have dd : (d:Int) = z%(n:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have small : d<n := by have h := Int.emod_lt_of_pos z nz; omega
    have div : (n:Int)*k + (d:Int)=z := by rw [dd,add_comm]; exact Int.emod_add_mul_ediv ..
    have eq : h=(g⁻¹*c^k)*(g*a^d*r) := by
      rw [pt,he,←div,zpow_add,zpow_natCast]; group
    have mem : m.norm.len (g*a^d*r)∈lengths :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨d,List.mem_range.mpr small,rfl⟩⟩
    refine ⟨g⁻¹*c^k,⟨c^k,⟨k,rfl⟩,rfl⟩,?_⟩
    rw [D.symm,eq]
    exact (MullerSchupp.CenterGeometry.dist_offset m.norm _ _).le.trans ((sum_bound _ _ mem).trans (Nat.le_max_left ..))
  · rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    let h := a^((n:Int)*k)
    have hh : h∈peripheralSubgroup P j := (peripheralSubgroup P j).zpow_mem ha _
    refine ⟨h,hh,?_⟩
    have ep : h=(g⁻¹*c^k)*g := by rw [pt]; simp [h]
    rw [ep]
    exact (MullerSchupp.CenterGeometry.dist_offset m.norm _ _).le.trans (Nat.le_max_right ..)

theorem peripheral (m : Marking ev) (P : Presentation A) (big : Powers.BigPowers A.gen)
    (embedded : HyperbolicallyEmbedded m P) (j:J) (ha : A.gen (A.base j)∈peripheralSubgroup P j) :
    ∃ Q : Nat,IsQuasiconvex m (peripheralSubgroup P j) Q := by
  obtain ⟨C,hyp⟩ := OrdinaryHyperbolicity.four_point m P big embedded
  obtain ⟨n,g,w,positive,long,eq,rotation⟩ := long_cyclic_word m big j (10*C+10)
  let c := read ev w
  have q := cyclic m c _ (track_rotations m C hyp w long rotation)
  have s := translate m _ _ q g⁻¹
  obtain ⟨R,inward,outward⟩ := axis_distance m P j ha n positive g c eq
  exact ⟨_,hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp _ _ _ R s inward outward⟩

#print axioms peripheral
end WellNestedWordProblem.Geometry.PeripheralQuasiconvex
