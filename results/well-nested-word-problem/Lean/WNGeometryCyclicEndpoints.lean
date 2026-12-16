import WNGeometryCommutingAxis
import WNGeometryPairStabilizer

/-! Every infinite-order element has two ordinary geodesic-ray poles.
First obtain poles for the commuting translation with bounded
cancellation. Its virtually cyclic pole stabilizer then supplies a
common nonzero power. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}

private theorem powers_of_long_corner (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (h x : G)
    (long : 5*C < 2*(wordDistance m).d x (h*x))
    (corner : 2*(wordDistance m).d x (h*x) ≤ (wordDistance m).d x (h*(h*x))+C) :
    Function.Injective (fun z : ℤ => h^z) ∧
      ∃ K : ℕ, ∀ i j, powerLength m h i + powerLength m h j ≤ powerLength m h (i+j)+K := by
  let D := wordDistance m
  let f (n : ℕ) := h^n*x
  let L (n : ℕ) := D.d x (h^n*x)
  let budget (_ : ℕ) := C
  have step (i j : ℕ) : D.d (f i) (f (i+j)) = L j := by
    change D.d (h^i*x) (h^(i+j)*x) = _
    rw [pow_add,mul_assoc,translated m]
  have big : 5*C < 2*L 1 := by simpa [L] using long
  have turn : 2*L 1 ≤ L 2+C := by simpa [L,pow_succ,pow_one,mul_assoc] using corner
  have zero : L 0 = 0 := by simp [L,D.refl]
  have base (n : ℕ) : D.d (f 0) (f n) = L n := by simp [f,L]
  have corners (n : ℕ) : BrokenGeodesic.Corners D f budget n := by
    intro i _
    change D.d (f i) (f (i+1)) + D.d (f (i+1)) (f ((i+1)+1)) ≤ D.d (f i) (f (i+2))+C
    rw [step i 1,step (i+1) 1,step i 2]
    omega
  have gaps (n : ℕ) : BrokenGeodesic.Gaps D C f budget n := by
    intro i _
    change C+C+3*C < 2*D.d (f i) (f (i+1))
    rw [step i 1]
    omega
  have advances (i : ℕ) : L i < L (i+1) := by
    have bound := BrokenGeodesic.prefix_bound C hyp f budget (i+1) (corners _) (gaps _) i (Nat.lt_succ_self _)
    rw [base,base,step i 1] at bound
    change L i + L 1 ≤ L (i+1) + C + C at bound
    omega
  have injective : Function.Injective (fun z : ℤ => h^z) := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr
    rintro finite
    obtain ⟨n,pos,eq⟩ := finite.exists_pow_eq_one
    have positive : L 0 < L n := (strictMono_nat_of_lt_succ advances) pos
    have vanish : L n = 0 := by simp [L,eq,D.refl]
    omega
  have almost (i j : ℕ) : L i + L j ≤ L (i+j)+3*C := by
    cases i with
    | zero => simp [zero]
    | succ k =>
      have bound := BrokenGeodesic.interior_excess C hyp f budget (k+1+j) (corners _) (gaps _) k (by omega)
      rw [base,base,step (k+1) j] at bound
      change L (k+1) + L j ≤ L (k+1+j)+C+2*C at bound
      omega
  let R := D.d 1 x
  have comparison (n : ℕ) : powerLength m h n ≤ L n + 2*R ∧ L n ≤ powerLength m h n + 2*R := by
    have eq : D.d (h^n) (h^n*x) = R := by simpa [R] using translated m (h^n) 1 x
    have a := D.triangle 1 x (h^n)
    have b := D.triangle x (h^n*x) (h^n)
    have c := D.triangle x 1 (h^n*x)
    have d := D.triangle 1 (h^n) (h^n*x)
    rw [D.symm (h^n*x) (h^n),eq] at b
    rw [D.symm x 1] at c
    rw [eq] at d
    change D.d 1 (h^n) ≤ L n + 2*R ∧ L n ≤ D.d 1 (h^n) + 2*R
    change D.d x (h^n) ≤ L n + R at b
    change L n ≤ R + D.d 1 (h^n*x) at c
    omega
  refine ⟨injective,3*C+6*R,fun i j => ?_⟩
  have a := (comparison i).1
  have b := (comparison j).1
  have c := (comparison (i+j)).2
  have d := almost i j
  omega

private theorem shadow_of_shadowed_positive_power (m : Marking ev) {g : G} {k : ℕ} (pos : 0 < k)
    {p : Boundary (wordDistance m) (1 : G)}
    (shadow : Shadows m (repr p) (fun n => (g^k)^n)) :
    Shadows m (repr p) (fun n => g^n) := by
  let D := wordDistance m
  obtain ⟨W,near⟩ := shadow
  let R := (Finset.range k).sup (powerLength m g)
  refine ⟨W+R,fun n => ?_⟩
  obtain ⟨i,hit⟩ := near (n/k)
  let u := (g^k)^(n/k)
  have rem : powerLength m g (n%k) ≤ R := Finset.le_sup
    (f := powerLength m g) (Finset.mem_range.mpr (Nat.mod_lt n pos))
  have split : g^n = u*g^(n%k) := by
    calc
      g^n = g^(k*(n/k)+n%k) := congrArg (fun l : ℕ => g^l) (Nat.div_add_mod n k).symm
      _ = u*g^(n%k) := by rw [pow_add,pow_mul]
  have hop : D.d u (g^n) ≤ R := by
    rw [split]
    simpa [powerLength] using ((translated m u 1 (g^(n%k))).le.trans rem)
  exact ⟨i,(D.triangle ..).trans (Nat.add_le_add hit hop)⟩

/-- Both signs of every infinite cyclic orbit have distinct ordinary
boundary poles. -/
theorem signed_power_endpoints (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {g : G} (injective : Function.Injective (fun z : ℤ => g^z)) :
    ∃ p q : Boundary (wordDistance m) (1 : G), p ≠ q ∧
      Shadows m (repr p) (fun n => g^n) ∧ Shadows m (repr q) (fun n => g⁻¹^n) := by
  obtain ⟨h,x,commutes,long,corner⟩ := exists_commuting_long_corner m C hyp injective
  obtain ⟨hi,K,almost⟩ := powers_of_long_corner m C hyp h x long corner
  obtain ⟨p,pos⟩ := positive_endpoint_of_almost_additive m C hyp h hi K almost
  obtain ⟨q,ne,neg⟩ := opposite_endpoint m C hyp p hi pos
  let α := boundaryAction m C hyp
  let H := boundaryStab α ({p,q} : Set _)
  have hi_inv : Function.Injective (fun z : ℤ => h⁻¹^z) := by
    intro i j e
    exact hi (by simpa using e)
  have holdp : α g p = p := (fixes_power_iff m C hyp hi pos g).mpr ⟨1,by decide,by simpa using commutes.eq⟩
  have holdq : α g q = q := (fixes_power_iff m C hyp hi_inv neg g).mpr
    ⟨1,by decide,by simpa using commutes.inv_right.eq⟩
  have hg : g ∈ H := by change α g '' ({p,q} : Set _) = {p,q}; simp [holdp,holdq]
  obtain ⟨hh,index⟩ := pole_stabilizer_index m C hyp hi ne.symm pos neg
  obtain ⟨k,hk,_,z,eq⟩ :=
    (Subgroup.zpowers (⟨h,hh⟩ : H)).exists_pow_mem_of_index_ne_zero index.index_ne_zero (⟨g,hg⟩ : H)
  have power : h^z = g^k := congrArg Subtype.val eq
  have positive : ∃ s : Boundary (wordDistance m) (1 : G), Shadows m (repr s) (fun n => g^n) := by
    cases z with
    | ofNat l =>
      have same : h^l = g^k := by simpa using power
      obtain ⟨W,hit⟩ := pos
      refine ⟨p,shadow_of_shadowed_positive_power m hk ⟨W,fun n => ?_⟩⟩
      change ∃ i, (wordDistance m).d ((repr p).pt i) ((g^k)^n) ≤ W
      rw [← same,← pow_mul]
      exact hit (l*n)
    | negSucc l =>
      have same : (h⁻¹)^(l+1) = g^k := by simpa only [zpow_negSucc,inv_pow] using power
      obtain ⟨W,hit⟩ := neg
      refine ⟨q,shadow_of_shadowed_positive_power m hk ⟨W,fun n => ?_⟩⟩
      change ∃ i, (wordDistance m).d ((repr q).pt i) ((g^k)^n) ≤ W
      rw [← same,← pow_mul]
      exact hit ((l+1)*n)
  obtain ⟨s,front⟩ := positive
  obtain ⟨t,diff,back⟩ := opposite_endpoint m C hyp s injective front
  exact ⟨s,t,diff.symm,front,back⟩

#print axioms signed_power_endpoints
end WellNestedWordProblem.Geometry.RayBoundary
