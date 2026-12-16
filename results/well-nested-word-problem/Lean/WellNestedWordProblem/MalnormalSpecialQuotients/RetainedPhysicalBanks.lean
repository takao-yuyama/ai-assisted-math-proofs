import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCollarCrossings
import WellNestedWordProblem.MalnormalSpecialQuotients.OccupiedBankParity

/-! The two banks of a retained physical cut are canonically
labelled by the signs of the incoming cut. This identification
commutes with translation, even when Artin labels reverse. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise Classical
noncomputable section

variable {K L V : Type} {E : L→L→Prop} {X : Local E V} {o : V} [Finite V] [Fintype L]
variable (ir : ∀ a,¬E a a) (p : K↪PhysicalWall E) (side : K→sites X o→Bool)
variable (reads : ∀ k (x y : sites X o),
  side k x≠side k y ↔ developedArtinSign (p k) x≠developedArtinSign (p k) y)

variable (C : Set (sites X o)) (cv : Convex (metric X o) C)
variable (visible : ∀ k,∃ x∈C,∃ y∈C,side k x≠side k y)

include reads cv visible in
private theorem occupied_retained_cut (k : K) :
    ∃ (e : ArtinDevelopedEdge X o),e.2.initial∈C ∧ e.2.terminal∈C ∧ e.2.physicalWall=p k := by
  obtain ⟨x,hx,y,hy,h⟩ := visible k
  obtain ⟨a,d,hd,he,wall⟩ := physical_wall_crosses_convex_collar cv (p k) hx hy ((reads k x y).mp h)
  exact ⟨⟨a,d⟩,hd,he,wall⟩

def retainedCutEdge (k : K) : ArtinDevelopedEdge X o :=
  (occupied_retained_cut p side reads C cv visible k).choose

theorem retained_cut_edge_physical (k : K) :
    (retainedCutEdge p side reads C cv visible k).2.physicalWall=p k :=
  (occupied_retained_cut p side reads C cv visible k).choose_spec.2.2

def retainedBankOrder (k : K) : Equiv.Perm Bool :=
  if side k (retainedCutEdge p side reads C cv visible k).2.initial then .refl Bool else Equiv.swap true false

def retainedOccupiedBank (k : K×Bool) : OccupiedArtinBank X o :=
  let d := retainedCutEdge p side reads C cv visible k.1
  ⟨d.1,d.2.nativeBank (retainedBankOrder p side reads C cv visible k.1 k.2)⟩

theorem retained_occupied_bank_coordinates (k : K×Bool) :
    occupiedBankCoordinates (retainedOccupiedBank p side reads C cv visible k)=
      (p k.1,retainedBankOrder p side reads C cv visible k.1 k.2) :=
  Prod.ext (retained_cut_edge_physical p side reads C cv visible k.1) rfl

include ir in
theorem retained_occupied_bank_halfspace (k : K×Bool) :
    artinBankHalfspace (retainedOccupiedBank p side reads C cv visible k).2=
      {x | side k.1 x=k.2} := by
  let d := retainedCutEdge p side reads C cv visible k.1
  let perm := retainedBankOrder p side reads C cv visible k.1
  let b := d.2.nativeBank (perm k.2)
  have wall : d.2.physicalWall=p k.1 := retained_cut_edge_physical p side reads C cv visible k.1
  have distinct : side k.1 d.2.initial≠side k.1 d.2.terminal := by
    apply (reads k.1 _ _).mpr
    rw [←wall]
    change d.2.physicalWall∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.2.initial d.2.terminal
    rw [developed_artin_edge_crosses_its_wall d]
    exact Set.mem_singleton _
  have choice : side k.1 (d.2.bankEndpoint (perm k.2))=k.2 := by
    change side k.1 (d.2.bankEndpoint (retainedBankOrder p side reads C cv visible k.1 k.2))=k.2
    unfold retainedBankOrder
    have cut : ∀ (s t q : Bool),s≠t →
        (if ((if s then Equiv.refl Bool else Equiv.swap true false) q) then s else t)=q := by decide
    simpa only [DevelopedEdge.bankEndpoint,apply_ite] using
      cut (side k.1 d.2.initial) (side k.1 d.2.terminal) k.2 distinct
  ext x
  change x∈artinBankHalfspace b ↔ side k.1 x=k.2
  rw [d.2.bank_halfspace_reads ir,wall]
  have both := not_iff_not.mp ((reads k.1 x (d.2.bankEndpoint (perm k.2))).symm)
  exact both.trans (by rw [choice])

variable {G : Type} [Group G] [MulAction G (sites X o)] [MulAction G K]
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)
variable (natural : ∀ (g : G) k x,side (g • k) (g • x)=side k x)

include ir natural in
theorem retained_occupied_bank_moves (g : G) (k : K) (b : Bool) :
    retainedOccupiedBank p side reads C cv visible (g • k,b)=
      (occupiedArtinBankAction ir iso).smul g (retainedOccupiedBank p side reads C cv visible (k,b)) := by
  let _ := occupiedArtinBankAction ir iso
  apply occupied_artin_bank_halfspace_injective ir
  change artinBankHalfspace (retainedOccupiedBank p side reads C cv visible (g • k,b)).2 =
    artinBankHalfspace (g • retainedOccupiedBank p side reads C cv visible (k,b)).2
  rw [retained_occupied_bank_halfspace ir,occupied_bank_halfspace_natural ir iso,retained_occupied_bank_halfspace ir]
  ext x
  obtain ⟨u,rfl⟩ := (MulAction.toPerm g).surjective x
  change g • u∈{x | side (g • k) x=b} ↔ g • u∈g • {x | side k x=b}
  rw [Set.smul_mem_smul_set_iff]
  change side (g • k) (g • u)=b ↔ side k u=b
  rw [natural]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.retained_occupied_bank_moves
