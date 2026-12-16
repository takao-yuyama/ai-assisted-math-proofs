import WNGeometryFiberSeparation
import WNGeometryFiberAccumulation
import WNGeometryFiniteTranslates

/-! Visual-depth finiteness of translates is equivalent to the
usual compact-set formulation of dynamical quasiconvexity. A finite
set of boundary points meeting all crossing continua suffices. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Topology
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)

variable {Z : Type} [TopologicalSpace Z] (α : G →* Z ≃ₜ Z)
variable (q : Boundary (wordDistance m) (1 : G) → Z)

def fiberOrbitMeeting (z : Z) (K L : Set Y) : Set Z :=
  {v | v ∈ range (fun g : G => α g z) ∧
    ∃ x ∈ K, ∃ y ∈ L, q x = v ∧ q y = v}

include hyp in
theorem separated_orbits_iff_compact_pairs (z : Z) :
    (∀ n : ℕ, (separatedFiberOrbit m α q z n).Finite) ↔
      ∀ K L : Set Y, IsCompact K → IsCompact L → Disjoint K L → (fiberOrbitMeeting m α q z K L).Finite := by
  classical
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let _ : CompactSpace Y := compact_boundary m C hyp
  constructor
  · intro finite K L kCompact lCompact disjoint
    obtain ⟨n, outside⟩ := compact_cone C hyp kCompact lCompact.isClosed.isOpen_compl
      (fun _ hx => Set.disjoint_left.mp disjoint hx)
    apply (finite n).subset
    rintro v ⟨orbit,x,xK,y,yL,qx,qy⟩
    exact ⟨orbit,x,y,qx,qy,fun close => outside x xK y close yL⟩
  · intro finite n
    have neighbourhood (p : Y) :
        ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, Close x y n := by
      obtain ⟨U, small, openU, pU⟩ := mem_nhds_iff.mp (cone_nhds C hyp p (n+C))
      refine ⟨U,openU,pU,fun x xU y yU => ?_⟩
      exact both_comp C hyp 1 n (close_swap m p x (n+C) (small xU)) (small yU)
    choose U openU pU closeU using neighbourhood
    have closed (p : Y) : ∃ K : Set Y, K ∈ 𝓝 p ∧ IsClosed K ∧ K ⊆ U p :=
      exists_mem_nhds_isClosed_subset ((openU p).mem_nhds (pU p))
    choose K nearK closedK subsetU using closed
    have cover : (univ : Set Y) ⊆ ⋃ p, interior (K p) := by
      intro p _
      exact mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr (nearK p)⟩
    obtain ⟨F, covering⟩ := isCompact_univ.elim_finite_subcover
      (fun p => interior (K p)) (fun _ => isOpen_interior) cover
    have each (p : Y) : (fiberOrbitMeeting m α q z (K p) (U p)ᶜ).Finite :=
      finite (K p) (U p)ᶜ (closedK p).isCompact (openU p).isClosed_compl.isCompact
        (Set.disjoint_left.mpr fun _ hx outside => outside (subsetU p hx))
    apply (F.finite_toSet.biUnion (fun p _ => each p)).subset
    rintro v ⟨orbit,x,y,qx,qy,apart⟩
    obtain ⟨p, hp, inside⟩ := mem_iUnion₂.mp (covering (mem_univ x))
    have xK := interior_subset inside
    have yOut : y ∉ U p := fun h => apart (closeU p x (subsetU p xK) y h)
    exact mem_iUnion₂.mpr ⟨p,hp,orbit,x,xK,y,yOut,qx,qy⟩

variable (equivariant : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))

include equivariant in
/-- A sufficient topological condition on the original boundary. A
finite set meeting every connected subset that meets both disjoint
compacts gives only finitely many crossing connected fibres. -/
theorem fiber_fg_of_finite_separating_sets {z : Z} (large : (q ⁻¹' {z}).Nontrivial)
    (connected : ∀ g : G, IsConnected (q ⁻¹' {α g z}))
    (separators : ∀ K L : Set Y, IsCompact K → IsCompact L → Disjoint K L →
      ∃ E : Set Y, E.Finite ∧
        ∀ F : Set Y, IsConnected F → (F ∩ K).Nonempty → (F ∩ L).Nonempty → (F ∩ E).Nonempty) :
    (fiberStabilizer α z).FG := by
  obtain ⟨n,enough⟩ := exists_depth_fiber_fg_of_finite_separated_orbit m C hyp α q equivariant large
  apply enough
  apply (separated_orbits_iff_compact_pairs m C hyp α q z).mpr ?_ n
  intro K L kCompact lCompact disjoint
  obtain ⟨E,finite,hit⟩ := separators K L kCompact lCompact disjoint
  apply (finite.image q).subset
  rintro _ ⟨⟨g,rfl⟩,x,xK,y,yL,qx,qy⟩
  obtain ⟨p,pF,pE⟩ := hit _ (connected g) ⟨x,qx,xK⟩ ⟨y,qy,yL⟩
  exact ⟨p,pE,pF⟩

#print axioms separated_orbits_iff_compact_pairs
#print axioms fiber_fg_of_finite_separating_sets

end WellNestedWordProblem.Geometry.RayBoundary
