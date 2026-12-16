import WNGeometryOrientationCore

/-! Every triple in a component of the wall dual has a unique graph
median. Its choices are the pointwise majorities of the three orientations. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}
attribute [local instance] Electric.Combing.toGroup

def majority (a b c:Orientation seeds) : Orientation seeds where
  chosen := {U | (U∈a.chosen ∧ U∈b.chosen) ∨ (U∈a.chosen ∧ U∈c.chosen) ∨ (U∈b.chosen ∧ U∈c.chosen)}
  contained := by rintro U (⟨ha,_⟩|⟨ha,_⟩|⟨hb,_⟩); exact a.contained ha; exact a.contained ha; exact b.contained hb
  opposite U member := by
    change (_ ∨ _ ∨ _) ↔ ¬(_ ∨ _ ∨ _)
    rw [a.opposite U member,b.opposite U member,c.opposite U member]; tauto
  coherent := by
    intro U hu V hv
    rcases hu with ⟨ua,ub⟩|⟨ua,uc⟩|⟨ub,uc⟩ <;> rcases hv with ⟨va,vb⟩|⟨va,vc⟩|⟨vb,vc⟩
    all_goals first | exact a.coherent U ua V va | exact b.coherent U ub V vb | exact c.coherent U uc V vc

def Between (a x b:Orientation seeds) : Prop :=
  (dualGraph seeds).Reachable a x ∧ (dualGraph seeds).Reachable x b ∧
    (dualGraph seeds).dist a x+(dualGraph seeds).dist x b=(dualGraph seeds).dist a b

private theorem disjoint_sides (a x b:Orientation seeds) : Disjoint (a.chosen\x.chosen) (x.chosen\b.chosen) :=
  Set.disjoint_left.mpr (fun _ h j=>h.2 j.1)

private theorem subset_union (a x b:Orientation seeds) :
    a.chosen\b.chosen ⊆ (a.chosen\x.chosen)∪(x.chosen\b.chosen) := by
  rintro U ⟨ha,nb⟩; by_cases hx:U∈x.chosen
  · exact .inr ⟨hx,nb⟩
  · exact .inl ⟨ha,hx⟩

theorem between_of_choices (a x b:Orientation seeds) (reach:(dualGraph seeds).Reachable a b)
    (common:a.chosen∩b.chosen⊆x.chosen) (chosen:x.chosen⊆a.chosen∪b.chosen) : Between a x b := by
  have bound := (walk_bound reach.some).1
  have eq : a.chosen\b.chosen=(a.chosen\x.chosen)∪(x.chosen\b.chosen) := by
    apply Set.Subset.antisymm (subset_union ..)
    rintro U (hx|hx)
    · exact ⟨hx.1,fun hb=>hx.2 (common ⟨hx.1,hb⟩)⟩
    · exact ⟨(chosen hx.1).resolve_right hx.2,hx.2⟩
  have un := eq ▸ bound
  have f := un.subset (Set.subset_union_left : a.chosen\x.chosen⊆_)
  have g := un.subset (Set.subset_union_right : x.chosen\b.chosen⊆_)
  refine ⟨⟨(exact_walk a x f).choose⟩,⟨(exact_walk x b g).choose⟩,?_⟩
  rw [distance_eq_walls a x f,distance_eq_walls x b g,distance_eq_walls a b bound,eq,Set.ncard_union_eq (disjoint_sides ..) f g]

theorem common_of_between {a x b:Orientation seeds} (bt:Between a x b) : a.chosen∩b.chosen⊆x.chosen := by
  obtain ⟨ax,xb,dist⟩ := bt
  have f := (walk_bound ax.some).1; have g := (walk_bound xb.some).1
  have bound := (walk_bound (ax.trans xb).some).1
  rw [distance_eq_walls a x f,distance_eq_walls x b g,distance_eq_walls a b bound,←Set.ncard_union_eq (disjoint_sides ..) f g] at dist
  intro U h
  by_contra no
  have strict : a.chosen\b.chosen ⊂ (a.chosen\x.chosen)∪(x.chosen\b.chosen) :=
    Set.ssubset_iff_subset_ne.mpr ⟨subset_union ..,fun e=>by
      have inc : U∈(a.chosen\x.chosen)∪(x.chosen\b.chosen) := .inl ⟨h.1,no⟩
      have back : U∈a.chosen\b.chosen := e ▸ inc
      exact back.2 h.2⟩
  exact (Nat.ne_of_lt (Set.ncard_lt_ncard strict (f.union g))) dist.symm

theorem median (a b c:Orientation seeds) (ab:(dualGraph seeds).Reachable a b) (bc:(dualGraph seeds).Reachable b c) :
    ∃!x:Orientation seeds,Between a x b ∧ Between b x c ∧ Between c x a := by
  let v := majority a b c
  have pick {U:Set G} : U∈v.chosen ↔
    (U∈a.chosen ∧ U∈b.chosen) ∨ (U∈a.chosen ∧ U∈c.chosen) ∨ (U∈b.chosen ∧ U∈c.chosen) := Iff.rfl
  refine ⟨v,⟨between_of_choices a v b ab (fun U h=>pick.mpr (.inl h)) (fun U h=>by
    rcases pick.mp h with ⟨p,_⟩|⟨p,_⟩|⟨q,_⟩; exact .inl p; exact .inl p; exact .inr q),
    between_of_choices b v c bc (fun U h=>pick.mpr (.inr (.inr h))) (fun U h=>by
      rcases pick.mp h with ⟨_,p⟩|⟨_,q⟩|⟨p,_⟩; exact .inl p; exact .inr q; exact .inl p),
    between_of_choices c v a (ab.trans bc).symm (fun U h=>pick.mpr (.inr (.inl ⟨h.2,h.1⟩))) (fun U h=>by
      rcases pick.mp h with ⟨p,_⟩|⟨_,q⟩|⟨_,q⟩; exact .inr p; exact .inl q; exact .inl q)⟩,?_⟩
  rintro x ⟨first,second,third⟩
  have into : v.chosen⊆x.chosen := by
    intro U h
    rcases pick.mp h with p|p|p
    · exact common_of_between first p
    · exact common_of_between third ⟨p.2,p.1⟩
    · exact common_of_between second p
  apply Orientation.ext_chosen
  apply Set.Subset.antisymm _ into
  intro U hx; by_contra neg
  have wall := x.contained hx
  exact (x.opposite U wall).mp (into ((v.opposite U wall).mpr neg)) hx

#print axioms median
end WellNestedWordProblem.Geometry.Walls
