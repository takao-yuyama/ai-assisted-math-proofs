import WellNestedWordProblem.CubicalGeometry.VertexLink
import WellNestedWordProblem.CubicalGeometry.FillingOrbitSquares

/-! The disjoint union of all vertex links, with the ambient action.
Its vertices are directed edges, and its adjacencies are ordered
corners of genuine squares. Finite cube orbits thus give finite
vertex and adjacency orbits in this graph. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

structure Germ (seeds : List (Set G)) where
  base : Vertices seeds
  tip : Vertices seeds
  edge : (dualGraph seeds).Adj base.val tip.val

@[ext] theorem Germ.ext' {a b : Germ seeds} (x : a.base=b.base) (y : a.tip=b.tip) : a=b := by
  cases a; cases b; congr

def germGraph (seeds : List (Set G)) : SimpleGraph (Germ seeds) where
  Adj a b := a.base=b.base ∧ a.tip≠b.tip ∧ ∃d : Vertices seeds,
    a.base≠d ∧ (dualGraph seeds).Adj a.tip.val d.val ∧ (dualGraph seeds).Adj b.tip.val d.val
  symm := ⟨fun _ _ ⟨eq,ne,d,away,h,k⟩ => ⟨eq.symm,ne.symm,d,eq ▸ away,k,h⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

@[instance_reducible] def germAction (disc : Discrete seeds) : MulAction G (Germ seeds) :=
  let _ := vertexAction disc
  { smul := fun g a => ⟨g•a.base,g•a.tip,translate_edge g a.edge⟩
    one_smul := fun a => Germ.ext' (one_smul G a.base) (one_smul G a.tip)
    mul_smul := fun g h a => Germ.ext' (mul_smul g h a.base) (mul_smul g h a.tip) }

theorem germ_move (disc : Discrete seeds) :
    let _ := germAction disc
    ∀g:G,∀{a b},(germGraph seeds).Adj a b → (germGraph seeds).Adj (g•a) (g•b) := by
  let _ := vertexAction disc
  let _ := germAction disc
  dsimp only
  intro g a b e
  obtain ⟨base,ne,d,apart,h,k⟩ := e
  exact ⟨congrArg (g•·) base,fun same => ne ((MulAction.injective g) same),g•d,
    fun same => apart ((MulAction.injective g) same),translate_edge g h,translate_edge g k⟩

theorem edge_cell {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) : IsDualCube {x.val,y.val} := by
  let t : Direction x := ⟨y,e⟩
  let U := side t
  have loc := choices_from_difference x.val y.val {U} (side_diff t)
  have empty := choices_from_difference x.val x.val ∅ (by simp)
  refine ⟨x.val,by simp,{U},by simpa [U] using (side_at t).1,?_,?_⟩
  · intro S sub
    by_cases h : U∈S
    · have eq := Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr h)
      exact ⟨y.val,by simp,eq ▸ loc⟩
    · have eq := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => h (Finset.mem_singleton.mp (sub hz) ▸ hz))
      exact ⟨x.val,by simp,eq ▸ empty⟩
  · intro z hz
    rcases (show z=x.val ∨ z=y.val by simpa using hz) with rfl|rfl
    · exact ⟨∅,Finset.empty_subset _,empty⟩
    · exact ⟨_,Finset.Subset.refl _,loc⟩

theorem germ_orbits (disc : Discrete seeds) (L : LocalFamily seeds) :
    let _ := germAction disc
    ∃R : Finset (Germ seeds), (∀a,∃g:G,g•a∈R) ∧
    ∀a b,(germGraph seeds).Adj a b → ∃g:G,g•a∈R ∧ g•b∈R := by
  classical
  let _ := germAction disc
  let U := L.cells.biUnion id
  let stamp (a : Germ seeds) := (a.base.val,a.tip.val)
  let S := {a : Germ seeds | stamp a∈U×ˢU}
  have fin : S.Finite := by
    have injective : Function.Injective stamp := fun _ _ e => Germ.ext' (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
    exact (U×ˢU).finite_toSet.preimage injective.injOn
  let R := fin.toFinset
  have record (c : Finset (Orientation seeds)) (g : G) (rep : c.image (translateChoice g)∈L.cells)
      (a : Germ seeds) (hb : a.base.val∈c) (ht : a.tip.val∈c) : g•a∈R := by
    apply fin.mem_toFinset.mpr
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_biUnion.mpr ⟨_,rep,Finset.mem_image_of_mem _ hb⟩,
      Finset.mem_biUnion.mpr ⟨_,rep,Finset.mem_image_of_mem _ ht⟩⟩
  refine ⟨R,?_,?_⟩
  · intro a
    let c : Finset (Orientation seeds) := {a.base.val,a.tip.val}
    have good : Good c := ⟨edge_cell a.edge,by
      intro v hv; rcases (show v=a.base.val ∨ v=a.tip.val by simpa [c] using hv) with rfl|rfl
      exact a.base.property; exact a.tip.property⟩
    obtain ⟨g,rep⟩ := L.cover c good
    exact ⟨g,record c g rep a (by simp [c]) (by simp [c])⟩
  · intro a b e
    obtain ⟨same,ne,d,away,h,k⟩ := e
    let c : Finset (Orientation seeds) := {a.base.val,a.tip.val,b.tip.val,d.val}
    have rel : (dualGraph seeds).Adj a.base.val b.tip.val := same ▸ b.edge
    have sq : IsDualCube c := actual_square a.edge h rel k ne away
    have good : Good c := ⟨sq,by
      intro v hv
      simp only [c,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      exact a.base.property; exact a.tip.property; exact b.tip.property; exact d.property⟩
    obtain ⟨g,rep⟩ := L.cover c good
    exact ⟨g,record c g rep a (by simp [c]) (by simp [c]),record c g rep b (by simp [c,←same]) (by simp [c])⟩

#print axioms germ_orbits
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
