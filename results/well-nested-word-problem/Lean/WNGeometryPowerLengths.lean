import WNGeometryBoundaryAxis

/-! For a power orbit shadowed by one geodesic ray, its ordinary word
lengths are additive up to one constant. The constant holds for every
pair of exponents, not just consecutive sample times. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

noncomputable def powerLength (m:Marking ev) (g:G) (n:Nat) := (wordDistance m).d 1 (g^n)

theorem power_subadd (m:Marking ev) (g:G) (i j:Nat) :
    powerLength m g (i+j)≤powerLength m g i+powerLength m g j := by
  let O := wordDistance m
  have step : O.d (g^i) (g^(i+j))=O.d 1 (g^j) := by rw [pow_add]; simpa using translated m (g^i) 1 (g^j)
  exact (O.triangle ..).trans (Nat.add_le_add_left step.le _)

theorem powers_diverge (m:Marking ev) {g:G} (inj:Function.Injective (fun z:Int=>g^z)) (R:Nat) :
    ∃N:Nat,∀n,N≤n → R≤powerLength m g n := by
  classical
  let O := wordDistance m
  let ball := (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  have inject : Function.Injective (fun n:Nat=>g^n) := by intro i j h; exact_mod_cast (inj (by simpa using h) : (i:Int)=j)
  let finite := ball.finite_toSet.preimage inject.injOn
  refine ⟨finite.toFinset.sup id+1,?_⟩
  intro n hn
  by_contra! small
  have member : n∈finite.toFinset := finite.mem_toFinset.mpr (List.mem_toFinset.mpr
    (MullerSchupp.Treewidth.contains_ball m 1 (g^n) R small.le))
  have := Finset.le_sup (f:=id) member
  change n≤finite.toFinset.sup id at this
  omega

theorem power_reverse (m:Marking ev) (g:G) (n:Nat) : powerLength m g⁻¹ n=powerLength m g n := by
  let O := wordDistance m
  change O.d 1 ((g⁻¹)^n)=O.d 1 (g^n)
  rw [inv_pow,←O.symm (g^n) 1]; simpa using (translated m (g^n) 1 (g^n)⁻¹).symm

theorem orbit_additive (m:Marking ev) (p:Boundary (wordDistance m) (1:G)) {g:G}
    (inj:Function.Injective (fun z:Int=>g^z)) (shadows:Shadows m (repr p) (fun n=>g^n)) :
    ∃K:Nat,∀i j,powerLength m g i+powerLength m g j≤powerLength m g (i+j)+K := by
  let O := wordDistance m
  let L := powerLength m g
  let r := repr p
  obtain ⟨W,samples⟩ := shadows
  choose t hit using samples
  have times (n:Nat) : t n≤L n+W ∧ L n≤t n+W := by
    have h : O.d (r.pt (t n)) (g^n)≤W := hit n
    have left := O.triangle 1 (g^n) (r.pt (t n)); rw [O.symm (g^n) (r.pt (t n)),r.rad] at left
    have right := O.triangle 1 (r.pt (t n)) (g^n); rw [r.rad] at right
    change t n≤O.d 1 (g^n)+W ∧ O.d 1 (g^n)≤t n+W; omega
  have bound (i j:Nat) (forward:t i≤t (i+j)) : L i+L j≤L (i+j)+4*W := by
    have diff : O.d (g^i) (g^(i+j))=L j := by rw [pow_add]; simpa [L,powerLength] using translated m (g^i) 1 (g^j)
    have l := O.triangle (g^i) (r.pt (t i)) (r.pt (t (i+j)))
    have h := O.triangle (g^i) (r.pt (t (i+j))) (g^(i+j))
    rw [O.symm (g^i) (r.pt (t i)),r.iso _ _ forward] at l; rw [diff] at h
    have x : O.d (r.pt (t i)) (g^i)≤W := hit i
    have y : O.d (r.pt (t (i+j))) (g^(i+j))≤W := hit _
    obtain ⟨_,il⟩ := times i; obtain ⟨ul,_⟩ := times (i+j); omega
  refine ⟨8*W,?_⟩
  intro i j
  obtain ⟨n,far⟩ := powers_diverge m inj (t i+t j+W)
  have nb (s:Nat) (large:n≤s) : t i+t j≤t s := by
    have a := far s large; change t i+t j+W≤L s at a; have b := (times s).2; omega
  have a := bound j n (by have h:=nb (j+n) (by omega); omega)
  have b := bound i (j+n) (by have h:=nb (i+(j+n)) (by omega); omega)
  have c := power_subadd m g (i+j) n
  change L ((i+j)+n)≤L (i+j)+L n at c; rw [Nat.add_assoc] at c
  change L i+L j≤L (i+j)+8*W
  omega

#print axioms orbit_additive
end WellNestedWordProblem.Geometry.RayBoundary
