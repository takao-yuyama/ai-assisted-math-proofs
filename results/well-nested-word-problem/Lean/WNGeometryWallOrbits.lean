import WNGeometryOuterWall

/-! Wall orbits and almost invariance for the actual complementary
components. Right translates are treated for all group elements, and
finite index also holds for the group preserving the unordered wall. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers (Edge)
open MullerSchupp.PathGrowth (SubgroupPredicate)
variable {G T : Type} [GroupLaw G] {ev : T→G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left' MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product

/-- Left translations preserving the unordered partition. -/
def WallStabilizer (U : G→Prop) (g : G) : Prop :=
  ∀ x y, (U (g⋆x) ↔ U (g⋆y)) ↔ (U x ↔ U y)

theorem wall_stabilizer_subgroup (U : G→Prop) : SubgroupPredicate (WallStabilizer U) where
  unit := by intro x y; simp
  mult := by intro g h a b x y; rw [GroupLaw.assoc,GroupLaw.assoc,a,b]
  inverse := by
    intro g hg x y
    simpa using (hg (ι g⋆x) (ι g⋆y)).symm

theorem side_in_wall {H U : G→Prop} {g : G} (k : SideStabilizer H U g) : WallStabilizer U g := by
  intro x y; rw [k.2,k.2]

private theorem translate_component (low H : G→Prop) (sub : SubgroupPredicate H)
    (preserve : ∀ h, H h → ∀ x, low (h⋆x) ↔ low x) {h : G} (hh : H h) (o x : G) :
    Outer ev low (h⋆o) (h⋆x) ↔ Outer ev low o x := by
  have forward {h : G} (hh : H h) {o x : G} (p : Outer ev low o x) : Outer ev low (h⋆o) (h⋆x) := by
    apply p.map (fun a => h⋆a) (fun a out ins => out ((preserve h hh a).mp ins))
    intro a b e
    obtain ⟨t,eq⟩ := e
    exact ⟨t,by rw [eq,GroupLaw.assoc]⟩
  exact ⟨fun q => by simpa using forward (sub.inverse hh) q,forward hh⟩

/-- Finitely many H-orbits of sides, with representatives selected from
vertices one generator away from a representative of the low vertices. -/
theorem finite_outer_orbits (m : Marking ev) (low H : G→Prop) (sub : SubgroupPredicate H)
    (preserve : ∀ h, H h → ∀ x, low (h⋆x) ↔ low x) (a : G) (inside : low a)
    (reps : List G) (cover : ∀ x, low x → ∃ h, H h ∧ ∃ b∈reps, x=h⋆b) :
    ∃ seeds : List G, ∀ o, ¬low o → ∃ b∈seeds, ∃ h, H h ∧ ¬low b ∧
      ∀ x, Outer ev low o (h⋆x) ↔ Outer ev low b x := by
  refine ⟨reps.flatMap (fun b => m.letters.map fun t => b⋆ev t),?_⟩
  intro o high
  obtain ⟨x,y,e,outside,hit⟩ := outer_crossing m low o a high inside
  have lx : low x := by
    apply Classical.byContradiction
    intro hx
    exact outside (.snoc hit (e.reverse m) hx)
  obtain ⟨h,hh,b,hb,ex⟩ := cover x lx
  obtain ⟨t,ey⟩ := e
  let s := b⋆ev t
  have eq : y=h⋆s := by rw [ey,ex,GroupLaw.assoc]
  have highS : ¬low s := fun l => hit.last (eq ▸ (preserve h hh s).mpr l)
  refine ⟨s,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨t,m.all t,rfl⟩⟩,h,hh,highS,?_⟩
  intro z
  have hh' : Outer ev low o (h⋆s) := eq ▸ hit
  have same : Outer ev low o (h⋆z) ↔ Outer ev low (h⋆s) (h⋆z) :=
    ⟨fun p => (hh'.reverse (fun _ _ => Edge.reverse m)).trans p,fun p => hh'.trans p⟩
  exact same.trans (translate_component low H sub preserve hh s z)

open Classical in
private theorem wall_maps_support {U : G→Prop} {g x : G} (s : WallStabilizer U g)
    (p : Support ev (fun z => decide (U z)) x) : Support ev (fun z => decide (U z)) (g⋆x) := by
  obtain ⟨y,e,cut⟩ := p
  have eq_dec (a b : G) : decide (U a)=decide (U b) ↔ (U a ↔ U b) := by simp
  refine ⟨g⋆y,?_,?_⟩
  · change Edge ev x y at e
    change Edge ev (g⋆x) (g⋆y)
    obtain ⟨t,rfl⟩ := e; exact ⟨t,(GroupLaw.assoc ..).symm⟩
  · exact fun eq => cut ((eq_dec x y).mpr ((s x y).mp ((eq_dec _ _).mp eq)))

/-- For an unordered wall, both the index bound and almost invariance use
the finite cover of the actual edge frontier by right cosets K b. -/
theorem wall_finite_index_almost_invariant (m : Marking ev) (low H : G→Prop)
    (sub : SubgroupPredicate H) (preserve : ∀ h, H h → ∀ z, low (h⋆z) ↔ low z)
    (a o : G) (inside : low a) (high : ¬low o) (reps : List G)
    (cover : ∀ x, low x → ∃ h, H h ∧ ∃ b∈reps, x=h⋆b) :
    let U := Outer ev low o
    let K := SideStabilizer H U
    (∃ cs : List G, ∀ g, WallStabilizer U g → ∃ k, K k ∧ ∃ c∈cs, g=k⋆c) ∧
    (∀ g : G, ∃ cs : List G, ∀ x, ¬(U x ↔ U (x⋆g)) → ∃ k, K k ∧ ∃ c∈cs, x=k⋆c) := by
  classical
  let U := Outer ev low o
  let K := SideStabilizer H U
  obtain ⟨⟨base,mem⟩,pool,bound⟩ := outer_frontier_cover m low H sub preserve a o inside high reps cover
  constructor
  · refine ⟨pool.map (fun b => b⋆ι base),?_⟩
    intro g hg
    obtain ⟨k,hk,b,hb,eq⟩ := bound _ (wall_maps_support (U:=U) hg mem)
    exact ⟨k,hk,b⋆ι base,List.mem_map.mpr ⟨b,hb,rfl⟩,by
      have h := congrArg (fun x => x⋆ι base) eq
      simpa [GroupLaw.assoc] using h⟩
  · intro g
    obtain ⟨w,eq⟩ := m.generates g
    have finite_changes (v : List T) : ∃ cs : List G, ∀ x, ¬(U x ↔ U (x⋆MullerSchupp.GrammarDifferences.read ev v)) →
      ∃ k, K k ∧ ∃ c∈cs, x=k⋆c := by
      induction v with
      | nil => exact ⟨[],fun x ne => False.elim (ne (by simp))⟩
      | cons t v ih =>
        obtain ⟨cs,previous⟩ := ih
        refine ⟨pool ++ cs.map (fun c => c⋆ι (ev t)),?_⟩
        intro x changed
        by_cases skip : U x ↔ U (x⋆ev t)
        · have changed' : ¬(U (x⋆ev t) ↔ U ((x⋆ev t)⋆MullerSchupp.GrammarDifferences.read ev v)) := by
            intro same
            exact changed (by simpa [MullerSchupp.GrammarDifferences.read,GroupLaw.assoc] using skip.trans same)
          obtain ⟨k,hk,c,hc,eq⟩ := previous _ changed'
          exact ⟨k,hk,c⋆ι (ev t),List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩),by
            have h := congrArg (fun a => a⋆ι (ev t)) eq
            simpa [GroupLaw.assoc] using h⟩
        · have atX : Support ev (fun z => decide (U z)) x := by
            refine ⟨x⋆ev t,⟨t,rfl⟩,?_⟩
            intro same; apply skip; simpa using same
          obtain ⟨k,hk,c,hc,eq⟩ := bound x atX
          exact ⟨k,hk,c,List.mem_append_left _ hc,eq⟩
    simpa only [eq] using finite_changes w

#print axioms finite_outer_orbits
#print axioms wall_finite_index_almost_invariant
end WellNestedWordProblem.Geometry.Walls
