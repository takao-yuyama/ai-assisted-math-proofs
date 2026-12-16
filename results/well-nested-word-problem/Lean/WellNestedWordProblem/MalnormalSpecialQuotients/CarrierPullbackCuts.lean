import WellNestedWordProblem.MalnormalSpecialQuotients.FreeCarrierOrbitCoordinates
import WNGeometryCoarseHelly
import WNGeometryHexagonIntegral

/-! A cut on the common edge group pulls back compatibly to
two different carrier developments on the principal orbit.
Enlarging the support by the edge displacement of the reading
keeps edges outside it on a single side. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.Geometry.Walls (NearSet)
open scoped Classical
noncomputable section

variable {A X : Type} [Group A] [MulAction A X]
variable {d : Distance A} {D : Distance X} {o : X}
variable (C : CarrierOrbitCoordinates d D o)

local instance instMulAction_wNMSQTCarrierPullbackCuts : MulAction A A where
  smul g h := g*h
  one_smul := one_mul
  mul_smul := mul_assoc

def pulledCarrierCut (side : A→Bool) : X→Bool := side ∘ C.read

def pulledCarrierSupport (K : Subgroup A) (r : ℕ) : Set X :=
  {x | NearSet d (r+C.stepBound) (C.read x) (K : Set A)}

theorem pulled_carrier_cut_at_base_orbit (side : A→Bool) (g : A) :
    pulledCarrierCut C side (g • o)=side g := by
  change side (C.read (g • o))=side g
  rw [C.onBaseOrbit]

theorem pulled_carrier_cut_invariant (K : Subgroup A) (side : A→Bool)
    (invariant : ∀ g∈K,∀ z,side (g*z)=side z) (g : A) (inK : g∈K) (x : X) :
    pulledCarrierCut C side (g • x)=pulledCarrierCut C side x := by
  change side (C.read (g • x))=side (C.read x)
  rw [C.equivariant,invariant g inK]

theorem pulled_carrier_cut_constant_away_from_support
    (geo : Geodesic d) (K : Subgroup A) (r : ℕ) (side : A→Bool)
    (constant : ∀ x y,d.d x y≤1 → ¬NearSet d r x (K : Set A) →
      ¬NearSet d r y (K : Set A) → side x=side y)
    {x y : X} (edge : D.d x y≤1) (outside : x∉pulledCarrierSupport C K r) :
    pulledCarrierCut C side x=pulledCarrierCut C side y := by
  obtain ⟨p,start,finish,length⟩ := geo (C.read x) (C.read y)
  have bound := C.edge x y edge
  have away (i : ℕ) (iN : i≤p.n) : ¬NearSet d r (p.v i) (K : Set A) := by
    rintro ⟨k,atK,near⟩
    have along := p.from_first i iN
    rw [start] at along
    have tri := d.triangle (C.read x) (p.v i) k
    exact outside ⟨k,atK,by omega⟩
  have eqAt (i : ℕ) (iN : i≤p.n) : side (p.v 0)=side (p.v i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have old : i≤p.n := by omega
      have next : d.d (p.v i) (p.v (i+1))≤1 := by
        rw [p.iso i (i+1) (by omega) iN]
        omega
      exact (ih old).trans (constant _ _ next (away i old) (away (i+1) iN))
  have eq := eqAt p.n le_rfl
  change side p.first=side p.last at eq
  rw [start,finish] at eq
  exact eq

private theorem subgroup_thickening_orbit_bank (K : Subgroup A) (r : ℕ)
    (left : ∀ g x y : A,d.d (g*x) (g*y)=d.d x y) (proper : {v : A | d.d v 1≤r}.Finite) :
    HasOrbitBank K {x | NearSet d r x (K : Set A)} := by
  let I := {v : A // d.d v 1≤r}
  let _ : Finite I := proper.to_subtype
  refine ⟨I,inferInstance,Subtype.val,?_⟩
  ext x
  constructor
  · rintro ⟨i,k,rfl⟩
    refine ⟨k.val,k.property,?_⟩
    have eq := left k.val i.val 1
    rw [mul_one] at eq
    exact eq.trans_le i.property
  · rintro ⟨k,inK,near⟩
    have eq := left k⁻¹ x k
    rw [inv_mul_cancel] at eq
    exact ⟨⟨k⁻¹*x,eq.trans_le near⟩,⟨k,inK⟩,mul_inv_cancel_left k x⟩

theorem pulled_carrier_support_has_orbit_bank [Finite (Orbit A X)] (K : Subgroup A) (r : ℕ)
    (left : ∀ g x y : A,d.d (g*x) (g*y)=d.d x y) (proper : ∀ s,{v : A | d.d v 1≤s}.Finite) :
    HasOrbitBank K (pulledCarrierSupport C K r) := by
  have source : HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set X) := by
    refine ⟨Orbit A X,inferInstance,Quotient.out,?_⟩
    ext x
    constructor
    · exact fun _=>Set.mem_univ _
    · intro _
      obtain ⟨a,eq⟩ := Quotient.exact (Quotient.out_eq (point A x)).symm
      exact ⟨point A x,⟨a,Subgroup.mem_top _⟩,eq⟩
  let T := {x : A | NearSet d (r+C.stepBound) x (K : Set A)}
  have target : HasOrbitBank K T := subgroup_thickening_orbit_bank K _ left (proper _)
  have lifted := equivariant_preimage_orbit_bank (MonoidHom.id A) C.read C.equivariant
    (fun x a b eq=>mul_right_cancel (show a*x=b*x from eq)) ⊤ K Set.univ T source target
  have eq₁ : (⊤ : Subgroup A)⊓K.comap (MonoidHom.id A)=K := by simp
  have eq₂ : Set.univ∩C.read ⁻¹' T=pulledCarrierSupport C K r := by simp [pulledCarrierSupport,T]
  rwa [eq₁,eq₂] at lifted

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.pulled_carrier_cut_constant_away_from_support
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.pulled_carrier_support_has_orbit_bank
