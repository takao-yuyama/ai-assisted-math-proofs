import WNSurfaceGraphPieceCovers
namespace WellNestedWordProblem.SurfaceGraph.Degree
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {V I G H T:Type} [Fintype V] [Fintype I] [Group G] [Group H] {ev:T→G}

theorem same_map (f:H→*G) {x y:H} (h:Ratio.Same x y) : Ratio.Same (f x) (f y) := by
  rcases h with e|e
  · obtain ⟨g,eq⟩ := isConj_iff.mp e
    exact Or.inl (isConj_iff.mpr ⟨f g,by simpa using congrArg f eq⟩)
  · obtain ⟨g,eq⟩ := isConj_iff.mp e
    exact Or.inr (isConj_iff.mpr ⟨f g,by simpa using congrArg f eq⟩)

private theorem annular {A:Type} [Group A] (m:Model A g b) (hg:g=0) (hb:b=2) (i j:Fin b) :
    Ratio.Same (m.generators.boundary i) (m.generators.boundary j) := by
  subst g; subst b; exact annulus_pair _ _ _

abbrev Ports (b:V→ℕ) := Σv,Fin (b v)

theorem vertex_covers_deep (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (circle:I→G) (live:∀i,MullerSchupp.ParentCosets.InfiniteOrder (circle i))
    (g b:V→ℕ) (A:V→Type) [∀v,Group (A v)] (model:∀v,Model (A v) (g v) (b v))
    (nonpos:∀v,2≤2*g v+b v) (embed:∀v,A v→*G) (site:Ports b→I) (deg:Ports b→ℕ)
    (pos:∀e,0<deg e) (attachment:∀e,Ratio.Same
      (embed e.1 ((model e.1).generators.boundary e.2)) ((circle (site e))^(deg e))) :
    ∃K:I→ℕ,(∀i,0<K i) ∧ (∀e,deg e∣K (site e) ∧ 3≤K (site e)/deg e) ∧
      ∀v,∃N:Subgroup (A v),N.Normal ∧ N.FiniteIndex ∧
        ∀i (a:A v) (n:ℕ),a*((model v).generators.boundary i)^n*a⁻¹∈N ↔ K (site ⟨v,i⟩)/deg ⟨v,i⟩∣n := by
  obtain ⟨K,kpos,index,across⟩ := Ratio.synchronized m wp circle live site deg pos
  refine ⟨K,kpos,index,fun v=>cover_piece (model v) (nonpos v) _ (fun i=>(index ⟨v,i⟩).2) ?_⟩
  intro hg hb i j
  have link := (Ratio.Same.symm (attachment ⟨v,i⟩)).trans
    ((same_map (embed v) (annular (model v) hg hb i j)).trans (attachment ⟨v,j⟩))
  exact across ⟨v,i⟩ ⟨v,j⟩ link

theorem vertex_covers (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (circle:I→G) (live:∀i,MullerSchupp.ParentCosets.InfiniteOrder (circle i))
    (g b:V→ℕ) (A:V→Type) [∀v,Group (A v)] (model:∀v,Model (A v) (g v) (b v))
    (nonpos:∀v,2≤2*g v+b v) (embed:∀v,A v→*G) (site:Ports b→I) (deg:Ports b→ℕ)
    (pos:∀e,0<deg e) (attachment:∀e,Ratio.Same
      (embed e.1 ((model e.1).generators.boundary e.2)) ((circle (site e))^(deg e))) :
    ∃K:I→ℕ,(∀i,0<K i) ∧ (∀e,deg e∣K (site e)) ∧
      ∀v,∃N:Subgroup (A v),N.Normal ∧ N.FiniteIndex ∧
        ∀i (a:A v) (n:ℕ),a*((model v).generators.boundary i)^n*a⁻¹∈N ↔ K (site ⟨v,i⟩)/deg ⟨v,i⟩∣n := by
  obtain ⟨K,posK,div,localData⟩ := vertex_covers_deep m wp circle live g b A model nonpos embed site deg pos attachment
  exact ⟨K,posK,fun e=>(div e).1,localData⟩

theorem boundary_count {A:Type} [Group A] (N:Subgroup A) [N.Normal] (a:A) (r:ℕ)
    (period:∀n:ℕ,a^n∈N ↔ r∣n) :
    (Subgroup.zpowers (QuotientGroup.mk' N a)).index*r=N.index := by
  let p := QuotientGroup.mk' N a
  have equiv (n:ℕ) : orderOf p∣n ↔ r∣n := by
    rw [orderOf_dvd_iff_pow_eq_one,←period]
    change (QuotientGroup.mk' N a)^n=1 ↔ _
    rw [←map_pow]; exact QuotientGroup.eq_one_iff _
  have ord : orderOf p=r := Nat.dvd_antisymm ((equiv r).mpr dvd_rfl) ((equiv _).mp dvd_rfl)
  have all := (Subgroup.zpowers p).index_mul_card
  rw [Nat.card_zpowers,ord] at all
  exact all

#print axioms vertex_covers
#print axioms boundary_count
end WellNestedWordProblem.SurfaceGraph.Degree
