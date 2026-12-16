import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralRestrictedWallLoops
import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicCompletionKernel

/-! Apply the projected loop estimate at every vertex reached
from a based peripheral elevation. The canonical retraction kills
the supported part after a conjugating path. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
noncomputable section

variable {L V Q : Type} [Finite L] [Finite V] [Finite Q] [Group Q] {E : L→L→Prop}
variable (X : Local E V) (o : V) (ρ : Artin E→*Q) (P : Peripheral X) [Finite P.W]

private abbrev Y := finiteCover X ρ
private abbrev Elevated := coverPeripheral ρ P
private abbrev Z := relativeRefined (Elevated X ρ P)

local instance instFiniteWProdElevated : Finite (Elevated X ρ P).W := inferInstanceAs (Finite (P.W×Q))

def developedCarrierAt (p : P.W) (x : sites X o) : Set (sites X o) :=
  {y | ∃ q : sites P.Y p, y.val=x.val*q.val}

omit [Finite P.W] in
private theorem restricted_loops_at_reached_vertex
    (p : P.W) (x : sites X o) (base : P.vertex p=proj X o x)
    (F : Set (Hyperplane (Y X ρ)))
    (trivial : ∀ z∈developedCarrierAt X o P p x, ∀ H : Subgroup (Artin E),
      (∀ g∈H, (∃ w∈developedCarrierAt X o P p x, w.val=z.val*g) ∧
        Path (CutLocal.cut (Y X ρ) Fᶜ)
          (voltagePoint X o ρ z) g (voltagePoint X o ρ z)) → H=⊥)
    (v : (Elevated X ρ P).W) {g : Artin E}
    (start : Path (Elevated X ρ P).Y (p,ρ x.val) g v) :
    loops (LabelRestriction.sublocal (·∈F) (Z X ρ P).Y) v=⊥ := by
  have native := (transfer P.Y ρ start).1
  have downstairs := (Elevated X ρ P).map_path start
  have imageRoot : (Elevated X ρ P).vertex (p,ρ x.val)=voltagePoint X o ρ x := Prod.ext base rfl
  rw [imageRoot] at downstairs
  obtain ⟨y,read,atY⟩ := lift_voltage_path X o ρ x downstairs
  have inY : y∈developedCarrierAt X o P p x := ⟨⟨g,_,native⟩,read⟩
  have origin : P.vertex v.1=proj X o y := (congrArg Prod.fst atY).symm
  have coordinate : ρ y.val=v.2 := congrArg (fun t : V×Q => t.2) atY
  have sheet : (v.1,ρ y.val)=v := Prod.ext rfl coordinate
  have stays (h : Artin E) (loop : h∈loops P.Y v.1) : ∃ w∈developedCarrierAt X o P p x, w.val=y.val*h := by
    let q : sites P.Y p := ⟨g*h,v.1,native.append loop⟩
    have source := P.map_path (native.append loop)
    change Path X (P.vertex p) q.val (P.vertex v.1) at source
    rw [base] at source
    have pp : Path X o (x.val*q.val) (P.vertex v.1) := (reaches X o x).append source
    let w : sites X o := ⟨_,P.vertex v.1,pp⟩
    exact ⟨w,⟨q,rfl⟩,by change x.val*(g*h)=y.val*h; rw [read,mul_assoc]⟩
  have no := finite_elevation_has_no_restricted_loops X o ρ P F
    (developedCarrierAt X o P p x) y v.1 origin stays (trivial y inY)
  rw [sheet] at no
  exact no

/-- For the actual relative wall labelling of a finite peripheral
elevation, every closed projected part supported on the chosen
labels gives the trivial canonical retraction. -/
theorem peripheral_retraction_trivial_for_projected_labels
    (p : P.W) (x : sites X o) (base : P.vertex p=proj X o x)
    (F : Set (Hyperplane (Y X ρ)))
    (trivial : ∀ z∈developedCarrierAt X o P p x, ∀ H : Subgroup (Artin E),
      (∀ g∈H, (∃ w∈developedCarrierAt X o P p x, w.val=z.val*g) ∧
        Path (CutLocal.cut (Y X ρ) Fᶜ)
          (voltagePoint X o ρ z) g (voltagePoint X o ρ z)) → H=⊥)
    (g h : Artin (adj (Y X ρ)))
    (supports : h∈Artin.inducedSubgroup (adj (Y X ρ)) (·∈F))
    (closes : g*h*g⁻¹∈pulledStabilizer (Z X ρ P).Y (p,ρ x.val)) :
    retraction (Z X ρ P).Y (p,ρ x.val) ⟨g*h*g⁻¹,closes⟩=1 := by
  let Z' := Z X ρ P
  let root : Z'.W := (p,ρ x.val)
  let _ : Finite Z'.W := inferInstanceAs (Finite (P.W×Q))
  apply LabelRestriction.retraction_of_conjugate_with_no_restricted_loop (·∈F) Z'.Y root g h supports closes
  let dest := (travel Z'.Y g (root,1)).1
  obtain ⟨v,k,path,_,returns⟩ := all_tracks Z'.Y g root
  have eq : dest=v := congrArg Prod.fst (returns 1)
  have read := relative_peripheral_path_original (Elevated X ρ P) path
  have empty := restricted_loops_at_reached_vertex X o ρ P p x base F trivial v read
  change loops (LabelRestriction.sublocal (·∈F) Z'.Y) dest=⊥
  rwa [eq]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.peripheral_retraction_trivial_for_projected_labels
