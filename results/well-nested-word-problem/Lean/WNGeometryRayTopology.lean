import WNGeometryBoundaryDepth

/-! The ordinary geodesic-ray boundary has the Gromov-product topology.
Boundaries of cone neighbourhoods need not be open. Uniform composition
of the product inequalities makes each such cone a neighbourhood. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.SequenceBoundary Filter Set
variable {X:Type} {D:Distance X} {o:X}

theorem deep_comp (C:Nat) (hyp:Rips.FourPoint D C) (o x y z:X) (n:Nat)
    (xy:Deep D o (n+C) x y) (yz:Deep D o (n+C) y z) : Deep D o n x z := by
  have p := hyp x z y o
  rw [D.symm y o,D.symm z o,D.symm x o] at p
  unfold Deep at *; omega

theorem both_comp (C:Nat) (hyp:Rips.FourPoint D C) (o:X) (n:Nat)
    {x y z:Nat→X} (xy:EventuallyBoth (Deep D o (n+C)) x y) (yz:EventuallyBoth (Deep D o (n+C)) y z) :
    EventuallyBoth (Deep D o n) x z := by
  obtain ⟨a,u⟩ := xy; obtain ⟨b,v⟩ := yz
  let k := max a b
  refine ⟨k,fun i j hi hj=>deep_comp C hyp o _ _ _ n
    (u i k ((Nat.le_max_left ..).trans hi) (Nat.le_max_left ..))
    (v k j (Nat.le_max_right ..) ((Nat.le_max_right ..).trans hj))⟩

theorem both_mono {n N:Nat} (le:n≤N) {r s:Nat→X} (h:EventuallyBoth (Deep D o N) r s) :
    EventuallyBoth (Deep D o n) r s := by
  obtain ⟨t,far⟩ := h; refine ⟨t,?_⟩
  intro i j it jt; have p := far i j it jt; unfold Deep at p ⊢; omega

noncomputable def repr (p:Boundary D o) : Ray D o := Quotient.out p

@[simp] theorem point_repr (p:Boundary D o) : point (repr p)=p := Quotient.out_eq p

def Close (p q:Boundary D o) (k:Nat) := EventuallyBoth (Deep D o k) (repr p).pt (repr q).pt

theorem close_symm {p q : Boundary D o} {k : ℕ} (h : Close p q k) : Close q p k := by
  obtain ⟨n,near⟩ := h
  refine ⟨n,fun i j hi hj => ?_⟩
  have depth := near j i hj hi
  unfold Deep at depth ⊢
  rw [D.symm ((repr q).pt i) ((repr p).pt j)]
  omega

theorem close_self (p:Boundary D o) (k:Nat) : Close p p k := by
  let r := repr p
  refine ⟨k,?_⟩
  intro i j ki kj; change Deep D o k (r.pt i) (r.pt j); unfold Deep; rw [r.rad i,r.rad j]
  rcases Nat.le_total i j with a|b
  · rw [r.iso i j a]; omega
  · rw [D.symm,r.iso j i b]; omega

instance topology (D:Distance X) (o:X) : TopologicalSpace (Boundary D o) where
  IsOpen S := ∀p∈S,∃k:Nat,∀q,Close p q k → q∈S
  isOpen_univ := fun _ _=>⟨0,fun _ _=>trivial⟩
  isOpen_inter := by
    intro U V hu hv p hp
    obtain ⟨j,uj⟩ := hu p hp.1; obtain ⟨k,vk⟩ := hv p hp.2
    exact ⟨max j k,fun q near=>⟨uj q (both_mono (Nat.le_max_left ..) near),vk q (both_mono (Nat.le_max_right ..) near)⟩⟩
  isOpen_sUnion := by
    intro S hs p hp
    obtain ⟨V,hV,hp⟩ := hp
    obtain ⟨k,within⟩ := hs V hV p hp
    exact ⟨k,fun q near=>⟨V,hV,within q near⟩⟩

theorem cone_nhds (C:Nat) (hyp:Rips.FourPoint D C) (p:Boundary D o) (k:Nat) :
    {q | Close p q k}∈nhds p := by
  let U : Set (Boundary D o) := {q | ∃j:Nat,∀z,Close q z j → Close p z k}
  apply mem_nhds_iff.mpr
  refine ⟨U,?_,?_,k,fun _ h=>h⟩
  · rintro q ⟨j,within⟩; exact within q (close_self q j)
  · rintro q ⟨j,within⟩
    exact ⟨j+C,fun y near=>⟨j+C,fun z further=>within z (both_comp C hyp o j near further)⟩⟩

theorem synchronized (C:Nat) (hyp:Rips.FourPoint D C) (r s:Ray D o) (k:Nat)
    (close:EventuallyBoth (Deep D o k) r.pt s.pt) : D.d (r.pt k) (s.pt k)≤2*C := by
  obtain ⟨n,both⟩ := close
  let t := max n k
  have h := both t t (Nat.le_max_left ..) (Nat.le_max_left ..)
  unfold Deep at h; rw [r.rad,s.rad] at h
  exact fellow hyp (r.seg t) (s.seg t) (r.start.trans s.start.symm) k (Nat.le_max_right ..) (Nat.le_max_right ..) h

#print axioms cone_nhds
end WellNestedWordProblem.Geometry.RayBoundary
