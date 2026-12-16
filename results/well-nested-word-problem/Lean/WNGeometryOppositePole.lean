import WNGeometryPowerLengths

/-! The negative powers of a positive shadow orbit admit an opposite
geodesic-ray endpoint. The two signed directions cannot coincide. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem shadow_at_radius (m:Marking ev) (r:Ray (wordDistance m) 1) (v:Nat→G) (shadow:Shadows m r v) :
    ∃B:Nat,∀n,(wordDistance m).d (r.pt ((wordDistance m).d 1 (v n))) (v n)≤B := by
  let O := wordDistance m
  obtain ⟨W,hit⟩ := shadow
  refine ⟨2*W,?_⟩; intro n
  obtain ⟨i,hi⟩ := hit n
  let l := O.d 1 (v n)
  have a := O.triangle 1 (r.pt i) (v n); rw [r.rad] at a
  have b := O.triangle 1 (v n) (r.pt i); rw [r.rad,O.symm (v n) (r.pt i)] at b
  change l ≤ i+O.d (r.pt i) (v n) at a; change i≤l+O.d (r.pt i) (v n) at b
  change O.d (r.pt i) (v n)≤W at hi
  have near : O.d (r.pt l) (r.pt i)≤W := by
    rcases Nat.le_total l i with le|le
    · rw [r.iso _ _ le]; omega
    · rw [O.symm,r.iso _ _ le]; omega
  exact (O.triangle ..).trans ((Nat.add_le_add near hi).trans (by omega))

private theorem orbit_ray (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g:G) (inj:Function.Injective (fun z:Int=>g^z)) (K:Nat)
    (add:∀i j,powerLength m g i+powerLength m g j≤powerLength m g (i+j)+K) :
    ∃s:Ray (wordDistance m) 1,∀i,(wordDistance m).d (s.pt (powerLength m g i)) (g^i)≤K+C := by
  let O := wordDistance m
  let L := powerLength m g
  have long (n:Nat) : ∃k:Nat,n≤k ∧ n≤L k := by
    obtain ⟨N,far⟩ := powers_diverge m inj n
    exact ⟨max N n,Nat.le_max_right ..,far _ (Nat.le_max_left ..)⟩
  choose e late big using long
  choose a starts ends extent using (fun n=>OrdinaryHyperbolicity.geodesic m (1:G) (g^(e n)))
  obtain ⟨r,r0,iso,toward⟩ := radial_limit m a starts (fun n=>extent n ▸ big n)
  let s : Ray O (1:G) := ⟨r,r0,iso⟩
  refine ⟨s,?_⟩; intro i
  let t := L i
  obtain ⟨n,inN,room,hit⟩ := toward t i
  let j := e n
  have ij : i≤j := inN.trans (late n)
  have total : t≤L j := by rw [extent n] at room; exact room
  have back := (a n).to_last t room
  rw [ends n,extent n,hit] at back
  change O.d (r t) (g^j)=L j-t at back
  have f := four m C hyp (r t) (g^j) (g^i)
  have offset : O.d (g^i) (g^j)=L (j-i) := by
    have e : g^j=g^i*g^(j-i) := by rw [←pow_add,Nat.add_sub_of_le ij]
    rw [e]; simpa [L,powerLength] using translated m (g^i) 1 (g^(j-i))
  have d : O.d 1 (r t)=t := s.rad t
  have low := add i (j-i)
  rw [Nat.add_sub_of_le ij] at low
  change t+L (j-i)≤L j+K at low
  change min ((O.d 1 (r t):Int)+L j-O.d (r t) (g^j)) ((L j:Int)+t-O.d (g^j) (g^i))≤
    (O.d 1 (r t):Int)+t-O.d (r t) (g^i)+C at f
  rw [d,back,O.symm (g^j) (g^i),offset] at f
  change O.d (r t) (g^i)≤K+C; omega

/-- Bounded loss in the lengths of positive powers gives a geodesic
ray shadowing the power orbit. -/
theorem positive_endpoint_of_almost_additive (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (g : G)
    (inj : Function.Injective (fun z : ℤ => g^z)) (K : ℕ)
    (add : ∀ i j, powerLength m g i + powerLength m g j ≤ powerLength m g (i+j) + K) :
    ∃ p : Boundary (wordDistance m) (1 : G), Shadows m (repr p) (fun n => g^n) := by
  let D := wordDistance m
  obtain ⟨r,near⟩ := orbit_ray m C hyp g inj K add
  let p := point r
  have same : Same (repr p) r := Quotient.exact (s := equivalence D 1) (point_repr p)
  have compare := uniform_same C hyp (repr p) r same
  refine ⟨p,2*C+(K+C),fun n => ⟨powerLength m g n,?_⟩⟩
  exact (D.triangle ..).trans (Nat.add_le_add (compare _) (near n))

theorem opposite_endpoint (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:Boundary (wordDistance m) (1:G)) {g:G} (inj:Function.Injective (fun z:Int=>g^z))
    (positive:Shadows m (repr p) (fun n=>g^n)) :
    ∃q:Boundary (wordDistance m) (1:G),q≠p ∧ Shadows m (repr q) (fun n=>(g⁻¹)^n) := by
  let O := wordDistance m
  let L := powerLength m g
  obtain ⟨K,almost⟩ := orbit_additive m p inj positive
  have inverses : Function.Injective (fun z:Int=>g⁻¹^z) := by intro i j h; simpa using inj (by simpa using h)
  have reverse (i j:Nat) : powerLength m g⁻¹ i+powerLength m g⁻¹ j≤powerLength m g⁻¹ (i+j)+K := by
    simpa only [power_reverse] using almost i j
  obtain ⟨s,shadow⟩ := orbit_ray m C hyp g⁻¹ inverses K reverse
  let q := point s
  have same : Same (repr q) s := Quotient.exact (s:=equivalence O 1) (point_repr q)
  have rigid := uniform_same C hyp (repr q) s same
  have near (n:Nat) : O.d ((repr q).pt (L n)) (g⁻¹^n)≤K+3*C := by
    have h:=shadow n; rw [power_reverse] at h
    exact (O.triangle ..).trans ((Nat.add_le_add (rigid (L n)) h).trans (by omega))
  refine ⟨q,?_,⟨K+3*C,fun n=>⟨L n,near n⟩⟩⟩
  intro eq
  obtain ⟨W,follows⟩ := shadow_at_radius m _ _ positive
  obtain ⟨n,large⟩ := powers_diverge m inj (W+K+3*C+1)
  have cap := O.triangle ((g⁻¹)^n) ((repr q).pt (L n)) (g^n)
  rw [O.symm ((g⁻¹)^n) ((repr q).pt (L n))] at cap
  have other : O.d ((repr q).pt (L n)) (g^n)≤W := eq ▸ follows n
  have diff : O.d ((g⁻¹)^n) (g^n)=L (n+n) := by
    rw [inv_pow]; change O.d (g^n)⁻¹ (g^n)=O.d 1 (g^(n+n))
    simpa [pow_add] using (translated m (g^n) (g^n)⁻¹ (g^n)).symm
  rw [diff] at cap; have h:=near n; have far:=large (n+n) (by omega)
  change W+K+3*C+1≤L (n+n) at far; omega

#print axioms opposite_endpoint
end WellNestedWordProblem.Geometry.RayBoundary
