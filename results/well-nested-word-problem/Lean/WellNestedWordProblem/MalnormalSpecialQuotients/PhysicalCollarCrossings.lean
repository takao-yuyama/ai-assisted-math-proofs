import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCutCorrespondence
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinBankWallClasses

/-! A cut visible on an incident orbit is crossed by a native edge
inside the convex collar. Independent oriented cut coordinates on
the framed group produce an embedding of the retained physical walls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
variable {L V : Type} {E : L→L→Prop} {Y : Local E V} {o : V} [Finite V]

theorem physical_wall_crosses_convex_collar {C : Set (sites Y o)}
    (convex : Convex (metric Y o) C) (w : PhysicalWall E)
    {x y : sites Y o} (left : x∈C) (right : y∈C)
    (apart : developedArtinSign w x≠developedArtinSign w y) :
    ∃ (a : L) (d : DevelopedEdge Y o a),d.initial∈C ∧ d.terminal∈C ∧ d.physicalWall=w := by
  have route := convex_artin_collar_unit_path convex left right
  have crossing {p q : sites Y o}
      (r : Relation.ReflTransGen (fun a b=>a∈C ∧ b∈C ∧ (metric Y o).d a b=1) p q)
      (ne : developedArtinSign w p≠developedArtinSign w q) :
      ∃ u∈C,∃ v∈C,(metric Y o).d u v=1 ∧ developedArtinSign w u≠developedArtinSign w v := by
    induction r with
    | refl => exact (ne rfl).elim
    | @tail a b _ edge previous =>
      by_cases eq : developedArtinSign w a=developedArtinSign w b
      · exact previous (fun same=>ne (same.trans eq))
      · exact ⟨a,edge.1,b,edge.2.1,edge.2.2,eq⟩
  obtain ⟨p,hp,q,hq,one,read⟩ := crossing route apart
  obtain ⟨a,d,⟨p',q'⟩|⟨p',q'⟩⟩ := developed_metric_unit_is_native_edge one
  · refine ⟨a,d,p'.symm ▸ hp,q'.symm ▸ hq,?_⟩
    have different : w∈physicalSeparators (developedArtinSign (X:=Y) (o:=o)) d.initial d.terminal := by
      change developedArtinSign w d.initial≠developedArtinSign w d.terminal
      rwa [p',q']
    rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge Y o)] at different
    exact (Set.mem_singleton_iff.mp different).symm
  · refine ⟨a,d,p'.symm ▸ hq,q'.symm ▸ hp,?_⟩
    have different : w∈physicalSeparators (developedArtinSign (X:=Y) (o:=o)) d.initial d.terminal := by
      change developedArtinSign w d.initial≠developedArtinSign w d.terminal
      rw [p',q']
      exact read.symm
    rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge Y o)] at different
    exact (Set.mem_singleton_iff.mp different).symm

end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G K L V : Type} [GroupLaw G] {seeds : List (Set G)}
variable {E : L→L→Prop} {Y : Local E V} {o : V} [Fintype L] [Finite V]
variable (disc : Discrete seeds)
variable (φ : Vertices seeds≃sites Y o)
variable (ir : ∀ a,¬E a a)
variable (iso : ∀ x y,(metric Y o).d (φ x) (φ y)=
  (WellNestedWordProblem.MalnormalSpecialQuotients.Hull.regionDistance (principal seeds 1)).d x y)

def groupSite (g : G) : Vertices seeds := ⟨principal seeds g,principal_reachable disc 1 g⟩

theorem principal_site_reads_cut (U : OrientedWalls seeds) (g : G) :
    U.val∈(groupSite disc g).val.chosen ↔ g∈U.val :=
  ⟨And.right,fun h=>⟨U.property,h⟩⟩

private theorem cut_of_same_boolean_differences (A B : Set G)
    (same : ∀ x y,¬(x∈A ↔ y∈A) ↔ ¬(x∈B ↔ y∈B)) :
    A=B ∨ A=Bᶜ := by
  classical
  by_cases read : ((1 : G)∈A ↔ (1 : G)∈B)
  · refine .inl (Set.ext fun x=>?_)
    have p := same 1 x
    tauto
  · refine .inr (Set.ext fun x=>?_)
    have p := same 1 x
    change x∈A ↔ x∉B
    tauto

include ir iso disc in
theorem marked_halfspaces_embed_as_physical_walls (U : K→OrientedWalls seeds)
    (both : ∀ k,(U k).val.Nonempty ∧ (U k).valᶜ.Nonempty)
    (distinct : ∀ {k j},k≠j → (U k).val≠(U j).val ∧ (U k).val≠(U j).valᶜ) :
    ∃ p : K↪PhysicalWall E,∀ k,dualCutMatchesPhysicalWall φ (U k).val (p k) := by
  classical
  choose p read using fun k=> (principal_halfspace_has_physical_wall ir φ iso disc (U k) (both k).1 (both k).2).exists
  have inj : Function.Injective p := by
    intro i j eq
    by_contra diff
    have same (x y : G) : ¬(x∈(U i).val ↔ y∈(U i).val) ↔ ¬(x∈(U j).val ↔ y∈(U j).val) := by
      rw [←principal_site_reads_cut disc (U i) x,←principal_site_reads_cut disc (U i) y,
        ←principal_site_reads_cut disc (U j) x,←principal_site_reads_cut disc (U j) y,
        read i,read j,eq]
    exact (cut_of_same_boolean_differences _ _ same).elim (distinct diff).1 (distinct diff).2
  exact ⟨⟨p,inj⟩,read⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_wall_crosses_convex_collar
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.marked_halfspaces_embed_as_physical_walls
