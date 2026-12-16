import WNGeometrySchreierVertices
import WNGeometryInvariantSides

/-! Boundary directions chosen for deep shortest coset representatives
are uniformly separated from both poles. Conversely the ordinary
projection of any fixed non-polar geodesic ray to the power axis is
bounded. -/
namespace WellNestedWordProblem.Geometry.Schreier
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product Set Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem avoid_pole_depth (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) {p:Boundary (wordDistance m) (1:G)}
    (shadow:Shadows m (repr p) (fun n=>g^n)) (σ:G→Boundary (wordDistance m) (1:G)) (Q:Nat)
    (tracks:∀x,(wordDistance m).d x ((repr (σ x)).pt ((wordDistance m).d 1 x))≤Q) :
    ∃ N : ℕ, ∀ x : G, N ≤ (wordDistance m).d 1 x →
      (∀ n : ℕ, (wordDistance m).d 1 x ≤ (wordDistance m).d (g^n) x) → ¬ Close p (σ x) N := by
  let O := wordDistance m
  obtain ⟨W,hits⟩ := shadow_at_radius m _ _ shadow
  obtain ⟨n,deep⟩ := powers_diverge m inj (W+2*C+Q+1)
  let t := powerLength m g n
  refine ⟨t,?_⟩
  intro x long minimal near
  let l := O.d 1 x
  let r := repr (σ x); let s := repr p
  have follow : O.d (s.pt t) (r.pt t)≤2*C := synchronized C hyp s r t near
  have h : O.d (s.pt t) (g^n)≤W := hits n
  have ray := r.iso t l long
  have one:=O.triangle (g^n) (s.pt t) (r.pt t); rw [O.symm (g^n) (s.pt t)] at one
  have two:=O.triangle (g^n) (r.pt t) (r.pt l); rw [ray] at two
  have three:=O.triangle (g^n) (r.pt l) x; rw [O.symm (r.pt l) x] at three
  have endnear : O.d x (r.pt l)≤Q := tracks x
  have least:l≤O.d (g^n) x := minimal n
  have high:t≥W+2*C+Q+1 := deep n le_rfl
  change t≤l at long; omega

private theorem avoid_pole (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) {p:Boundary (wordDistance m) (1:G)}
    (shadow:Shadows m (repr p) (fun n=>g^n)) (σ:G→Boundary (wordDistance m) (1:G)) (Q:Nat)
    (tracks:∀x,(wordDistance m).d x ((repr (σ x)).pt ((wordDistance m).d 1 x))≤Q) :
    ∃(N:Nat) (U:Set (Boundary (wordDistance m) (1:G))),IsOpen U ∧ p∈U ∧ ∀x:G,
      N≤(wordDistance m).d 1 x → (∀n:Nat,(wordDistance m).d 1 x≤(wordDistance m).d (g^n) x) → σ x∉U := by
  obtain ⟨N,avoid⟩ := avoid_pole_depth m C hyp inj shadow σ Q tracks
  let U := interior {q | Close p q N}
  exact ⟨N,U,isOpen_interior,mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp p N),
    fun x hx near positive => avoid x hx near (show σ x ∈ {q | Close p q N} from interior_subset positive)⟩

/-- Directions of deep shortest coset representatives stay outside
uniform cones at both endpoints of the power axis. -/
theorem visual_directions_away_from_poles (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    {g : G} (inj : Function.Injective (fun z : ℤ => g^z))
    {p q : Boundary (wordDistance m) (1 : G)}
    (pos : Shadows m (repr p) (fun n => g^n)) (neg : Shadows m (repr q) (fun n => g⁻¹^n))
    (σ : G → Boundary (wordDistance m) (1 : G)) (Q : ℕ)
    (tracks : ∀ x, (wordDistance m).d x ((repr (σ x)).pt ((wordDistance m).d 1 x)) ≤ Q) :
    ∃ N : ℕ, ∀ v : Vertex g, N ≤ (wordDistance m).d 1 (normal m g v) →
      ¬ Close p (σ (normal m g v)) N ∧ ¬ Close q (σ (normal m g v)) N := by
  have ii : Function.Injective (fun z : ℤ => g⁻¹^z) := by intro x y eq; exact inj (by simpa using eq)
  obtain ⟨r,hr⟩ := avoid_pole_depth m C hyp inj pos σ Q tracks
  obtain ⟨s,hs⟩ := avoid_pole_depth m C hyp ii neg σ Q tracks
  refine ⟨max r s,fun v length => ⟨?_,?_⟩⟩
  · intro near
    exact hr _ ((Nat.le_max_left _ _).trans length)
      (fun n => by simpa using normal_nearest m g v (n : ℤ))
      (both_mono (Nat.le_max_left _ _) near)
  · intro near
    exact hs _ ((Nat.le_max_right _ _).trans length)
      (fun n => by simpa [inv_pow] using normal_nearest m g v (-(n : ℤ)))
      (both_mono (Nat.le_max_right _ _) near)

theorem compact_directions (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n))
    (σ:G→Boundary (wordDistance m) (1:G)) (Q:Nat)
    (tracks:∀x,(wordDistance m).d x ((repr (σ x)).pt ((wordDistance m).d 1 x))≤Q) :
    ∃(N:Nat) (D:Set (Boundary (wordDistance m) (1:G))),IsCompact D ∧ D⊆({p,q}:Set _)ᶜ ∧
      ∀v:Vertex g,N≤(wordDistance m).d 1 (normal m g v) → σ (normal m g v)∈D := by
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  have ii : Function.Injective (fun z:Int=>g⁻¹^z) := by intro a b h; exact inj (by simpa using h)
  obtain ⟨n,U,ou,pu,above⟩ := avoid_pole m C hyp inj pos σ Q tracks
  obtain ⟨r,V,ov,qv,below⟩ := avoid_pole m C hyp ii neg σ Q tracks
  refine ⟨max n r,(U∪V)ᶜ,(ou.union ov).isClosed_compl.isCompact,?_,?_⟩
  · intro x hx; simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact hx (Or.inl pu)
    · exact hx (Or.inr qv)
  · intro v large
    have upper := above (normal m g v) ((Nat.le_max_left ..).trans large) (fun i=>by simpa using normal_nearest m g v (i:Int))
    have lower := below (normal m g v) ((Nat.le_max_right ..).trans large) (fun i=>by simpa [inv_pow] using normal_nearest m g v (-(i:Int)))
    exact fun h=>h.elim upper lower

private theorem projected_positive_of_not_close (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p : Boundary (wordDistance m) (1:G)} {g:G} (near:Shadows m (repr p) (fun n=>g^n)) (k : ℕ) :
    ∃ K : ℕ, ∀ s : Boundary (wordDistance m) (1:G), ¬Close p s k →
      ∀ i n : ℕ, (wordDistance m).d (g^n) ((repr s).pt i) ≤ i → powerLength m g n ≤ K := by
  let O := wordDistance m
  obtain ⟨W,tracks⟩ := shadow_at_radius m _ _ near
  refine ⟨2*(k+2*C)+2*W,?_⟩
  intro s away i n less
  let r := repr p; let u := repr s; let t := powerLength m g n
  have before := finite_depth m C hyp p s k away t i
  have hit : O.d (g^n) (r.pt t)≤W := by rw [O.symm]; exact tracks n
  have cutoff:=perturb m (g^n) (r.pt t) (u.pt i) W hit
  have above : (t:Int)≤gp m (g^n) (u.pt i) := by
    change (t:Int)≤(t:Int)+O.d 1 (u.pt i)-O.d (g^n) (u.pt i)
    rw [u.rad]; change O.d (g^n) (u.pt i) ≤ i at less; omega
  change gp m (r.pt t) (u.pt i)≤2*((k:Int)+2*C) at before
  change t≤2*(k+2*C)+2*W; omega

theorem projected_ray_of_not_close (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q : Boundary (wordDistance m) (1:G)} {g:G}
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n)) (k : ℕ) :
    ∃ K : ℕ, ∀ s : Boundary (wordDistance m) (1:G), ¬Close p s k → ¬Close q s k →
      ∀ i : ℕ, ∀ z : ℤ, (wordDistance m).d (g^z) ((repr s).pt i) ≤ i →
      (wordDistance m).d 1 (g^z)≤K := by
  obtain ⟨P,upper⟩ := projected_positive_of_not_close m C hyp pos k
  obtain ⟨Q,lower⟩ := projected_positive_of_not_close m C hyp neg k
  refine ⟨max P Q,?_⟩; rintro s sp sq i (n|n) near
  · exact (upper s sp i n near).trans (Nat.le_max_left ..)
  · have pow : g^(Int.negSucc n)=g⁻¹^(n+1) := by simp [zpow_negSucc,inv_pow]
    rw [pow] at near ⊢
    exact (lower s sq i (n+1) near).trans (Nat.le_max_right ..)

theorem projected_ray (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q s:Boundary (wordDistance m) (1:G)} (sp:s≠p) (sq:s≠q) {g:G}
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n)) :
    ∃ K : ℕ, ∀ i : ℕ, ∀ z : ℤ, (wordDistance m).d (g^z) ((repr s).pt i) ≤ i →
      (wordDistance m).d 1 (g^z)≤K := by
  let X := Boundary (wordDistance m) (1:G)
  let _ : T2Space X := hausdorff_boundary m C hyp
  obtain ⟨r,hr⟩ := (isClosed_singleton.isOpen_compl (s:=({s}:Set X))) p sp.symm
  obtain ⟨t,ht⟩ := (isClosed_singleton.isOpen_compl (s:=({s}:Set X))) q sq.symm
  obtain ⟨B,bound⟩ := projected_ray_of_not_close m C hyp pos neg (max r t)
  exact ⟨B,bound s (fun near => hr s (both_mono (Nat.le_max_left _ _) near) rfl)
    (fun near => ht s (both_mono (Nat.le_max_right _ _) near) rfl)⟩

#print axioms compact_directions
#print axioms projected_ray
end WellNestedWordProblem.Geometry.Schreier
