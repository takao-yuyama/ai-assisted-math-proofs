import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralFrame
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOrbitMetric
import WellNestedWordProblem.CubicalGeometry.PeripheralNeighborhoods
import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners

/-! The actual peripheral developments in a finite Salvetti model
have uniformly bounded coarse intersections. The bound uses the
intrinsic marking of the based group and its almost malnormal family. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G L V T I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {ev : T → G}

private theorem developed_near_loops {U : Type} [Finite U] (Y : Local E U) (p : U) :
    ∃ B : ℕ, ∀ v : sites Y p, ∃ h : loops Y p, dist E v.val h.val ≤ B := by
  let _ : GroupLaw (loops Y p) := WNPlane.projectLaw _
  let identity : loops Y p ≃* loops Y p := MulEquiv.refl _
  obtain ⟨B,f,_,close⟩ := selection Y p identity
  exact ⟨B,fun v => ⟨f v,close v⟩⟩

variable (X : Local E V) (o : V) (e : G ≃* loops X o)
variable (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)

variable [∀ i,Finite (Z i).W]

omit [Finite V] in
theorem peripheral_support_near
    (based : ∀ i,p.basedLoops i = (P i).map (inclusion X o e)) :
    ∃ B : ℕ, ∀ (c : Coset P) (v : sites X o), v ∈ peripheralSupport X o e P Z p c →
      ∃ g : G, representative P c.label g = c ∧
        (metric X o).d v (orbitPoint X o e g) ≤ B := by
  classical
  choose B near using fun i => developed_near_loops (Z i).Y (p i)
  let R (i : I) := B i + size E (p.offset i)
  refine ⟨Finset.univ.sup R,?_⟩
  rintro ⟨i,q⟩ v ⟨x,coord⟩
  obtain ⟨a,dist_⟩ := near i x
  let u := p.offset i
  have member : u*a.val*u⁻¹ ∈ (P i).map (inclusion X o e) := based i ▸ p.based_of_loop i a.property
  obtain ⟨h,hp,hread⟩ := member
  refine ⟨q.out*h,?_,?_⟩
  · apply congrArg (Coset.mk i)
    exact (QuotientGroup.mk_mul_of_mem _ hp).trans (QuotientGroup.out_eq' q)
  · change dist E v.val (inclusion X o e (q.out*h)) ≤ _
    rw [←coord,map_mul,hread]
    change dist E (inclusion X o e q.out*u*x.val)
      (inclusion X o e q.out*(u*a.val*u⁻¹)) ≤ _
    rw [mul_assoc (inclusion X o e q.out) u x.val,translate_dist]
    apply le_trans _ (Finset.le_sup (f := R) (Finset.mem_univ i))
    change _ ≤ B i + size E u
    have moved : dist E (u*x.val) (u*a.val) ≤ B i := by rwa [translate_dist]
    have offset : dist E (u*a.val) (u*a.val*u⁻¹) = size E u := by
      change size E ((u*a.val)⁻¹*(u*a.val*u⁻¹)) = _
      rw [inv_mul_cancel_left,size_inv]
    exact ((wordMetric E).triangle (u*x.val) (u*a.val) _).trans (Nat.add_le_add moved offset.le)

/-- Every coarse intersection of distinct peripheral elevations has
uniformly bounded diameter at a fixed radius. -/
theorem peripheral_support_overlap (m : Marking ev)
    (based : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (almostMalnormal : ∀ i j (g : G),
      Infinite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom : Subgroup G) → i = j ∧ g ∈ P i)
    (radius : ℕ) :
    ∃ M : ℕ, ∀ c d : Coset P, c ≠ d →
      OverlapBound (metric X o) (peripheralSupport X o e P Z p c)
        (peripheralSupport X o e P Z p d) radius M := by
  classical
  let D := metric X o
  let φ := orbitPoint X o e
  obtain ⟨A,s,_,dense⟩ := selection X o e
  obtain ⟨L,lip⟩ := orbit_lip X o e m
  obtain ⟨B,close⟩ := peripheral_support_near X o e P Z p based
  obtain ⟨K,proper⟩ := orbit_proper X o e m (A+radius+B)
  obtain ⟨N,diam⟩ := bounded_neighborhoods m P almostMalnormal K
  have near (c : Coset P) (v : sites X o)
      (inside : v ∈ Superconvex.neighborhood D (peripheralSupport X o e P Z p c) radius) :
      Near m P c (s v) K := by
    obtain ⟨z,hz,bound⟩ := inside
    obtain ⟨g,tag,within⟩ := close c z hz
    have first := D.triangle (φ (s v)) v z
    have final := D.triangle (φ (s v)) z (φ g)
    rw [D.symm (φ (s v)) v] at first
    have dx : D.d v (φ (s v)) ≤ A := dense v
    change D.d z (φ g) ≤ B at within
    exact ⟨g,tag,proper _ _ (show D.d (φ (s v)) (φ g) ≤ _ by omega)⟩
  refine ⟨2*A+L*N,?_⟩
  intro c d distinct v hv w hw
  have near_sources := diam c d distinct (s v) (s w)
    (near c v hv.1) (near d v hv.2) (near c w hw.1) (near d w hw.2)
  have across : D.d (φ (s v)) (φ (s w)) ≤ L*N :=
    (lip (s v) (s w)).trans (Nat.mul_le_mul_left L near_sources)
  have dx : D.d v (φ (s v)) ≤ A := dense v
  have dy : D.d w (φ (s w)) ≤ A := dense w
  have t := D.triangle v (φ (s v)) w
  have u := D.triangle (φ (s v)) (φ (s w)) w
  rw [D.symm (φ (s w)) w] at u
  change D.d v w ≤ _
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.peripheral_support_overlap
