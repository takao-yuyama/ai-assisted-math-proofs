import WNNormalPatternComponents
import WNNormalPatternRealization

/-! A component whose vertices all lie on edges through one lifted vertex
covers a component of that vertex's link at the level of graphs. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set SimpleGraph WNExternal.OpenAI.Polyhedron

variable {V G A P : Type*} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

namespace LiftedCell

/-- A base vertex together with its sheet belongs to a lifted cell. -/
structure HasVertex {k : ℕ} (c : LiftedCell v A k) (x : V × A) : Prop where
  member : x.1 ∈ c.base.val
  sheet : c.sheet ⟨x.1, member⟩ = x.2

theorem Incidence.hasVertex {k l : ℕ} {e : LiftedCell v A k} {f : LiftedCell v A l}
    (ef : e.Incidence f) {x : V × A} (inE : e.HasVertex x) : f.HasVertex x :=
  ⟨ef.base_subset inE.member, (ef.sheet_eq ⟨x.1,inE.member⟩).trans inE.sheet⟩

theorem Incidence.hasVertex_of_mem {k l : ℕ} {e : LiftedCell v A k} {f : LiftedCell v A l}
    (ef : e.Incidence f) {x : V × A} (inF : f.HasVertex x) (member : x.1 ∈ e.base.val) :
    e.HasVertex x :=
  ⟨member, (ef.sheet_eq ⟨x.1,member⟩).symm.trans inF.sheet⟩

theorem same_triangle_of_common_edges {e d : LiftedCell v A 2} {f h : LiftedCell v A 3}
    (ef : e.Incidence f) (df : d.Incidence f) (eh : e.Incidence h) (dh : d.Incidence h)
    (different : e ≠ d) : f = h := by
  have baseDifferent : e.base ≠ d.base :=
    fun eq => different (eq_of_same_base_incident (by decide) ef df eq)
  apply eq_of_incident_same_base (by decide) ef eh
  exact Subtype.ext ((edges_cover_triangle ef.base_subset df.base_subset baseDifferent).symm.trans
    (edges_cover_triangle eh.base_subset dh.base_subset baseDifferent))

/-- In a triangle, beside a given edge incident to a corner there is at most
one other edge incident to the same corner. -/
theorem eq_other_edge_at_corner {e d d' : LiftedCell v A 2} {f : LiftedCell v A 3}
    (ef : e.Incidence f) (df : d.Incidence f) (d'f : d'.Incidence f) {x : V × A}
    (ex : e.HasVertex x) (dx : d.HasVertex x) (d'x : d'.HasVertex x)
    (ne : d ≠ e) (ne' : d' ≠ e) : d = d' := by
  have card : (f.base.val \ e.base.val).card = 1 := by
    rw [Finset.card_sdiff_of_subset ef.base_subset, f.base.property.2, e.base.property.2]
  obtain ⟨z, unique⟩ := Finset.card_eq_one.mp card
  have out : z ∉ e.base.val := by
    have hz : z ∈ f.base.val \ e.base.val := by rw [unique]; simp
    exact (Finset.mem_sdiff.mp hz).2
  have pair_ne : x.1 ≠ z := fun eq => out (eq ▸ ex.member)
  have pair_of {b : LiftedCell v A 2} (bf : b.Incidence f) (bx : b.HasVertex x) (different : b ≠ e) :
      b.base.val = {x.1,z} := by
    have notSubset : ¬ b.base.val ⊆ e.base.val := by
      intro subset
      apply different
      apply eq_of_same_base_incident (by decide) bf ef
      apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le subset (by rw [e.base.property.2,b.base.property.2])
    obtain ⟨a, ha, outside⟩ := Finset.not_subset.mp notSubset
    have inSdiff : a ∈ f.base.val \ e.base.val := Finset.mem_sdiff.mpr ⟨bf.base_subset ha,outside⟩
    rw [unique] at inSdiff
    have zIn : z ∈ b.base.val := (Finset.mem_singleton.mp inSdiff) ▸ ha
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact bx.member
      · obtain rfl := Finset.mem_singleton.mp hi
        exact zIn
    · rw [b.base.property.2, Finset.card_pair pair_ne]
  apply eq_of_same_base_incident (by decide) df d'f
  exact Subtype.ext ((pair_of df dx ne).trans (pair_of d'f d'x ne').symm)

/-- The vertices of the link are lifted edges through the specified vertex. -/
abbrev LinkVertex (v : Voltage K G) (x : V × A) := {e : LiftedCell v A 2 // e.HasVertex x}

/-- In the link, two lifted edges meet when they are faces of a common lifted triangle. -/
def linkGraph (v : Voltage K G) (x : V × A) : SimpleGraph (LinkVertex v x) where
  Adj e d := e ≠ d ∧ ∃ f : LiftedCell v A 3, e.val.Incidence f ∧ d.val.Incidence f
  symm := ⟨fun _ _ ⟨ne,f,ef,df⟩ => ⟨ne.symm,f,df,ef⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end LiftedCell

namespace NormalType

variable (s : NormalType (LiftIncidence v A) P)

abbrev ArcComponent (root : P) := {q : P | s.arcGraph.Reachable root q}

abbrev componentGraph (root : P) : SimpleGraph (s.ArcComponent root) :=
  s.arcGraph.induce {q | s.arcGraph.Reachable root q}

variable {root : P} {x : V × A} (atCorner : ∀ q, s.arcGraph.Reachable root q → (s.edge q).HasVertex x)

/-- Map the component to the link using the edge carrying each pattern vertex. -/
def componentToLink : s.componentGraph root →g LiftedCell.linkGraph v x where
  toFun q := ⟨s.edge q.val, atCorner q.val q.property⟩
  map_rel' := by
    intro q r adj
    change s.arcGraph.Adj q.val r.val at adj
    obtain ⟨g, first, last⟩ := adj
    have ef : (s.edge q.val).Incidence g.face := first ▸ g.property
    have df : (s.edge r.val).Incidence g.face := last ▸ s.other_incidence g
    refine ⟨fun eq => s.other_edge g ?_,g.face,ef,df⟩
    rw [last, first]
    exact (congrArg Subtype.val eq).symm

/-- Through each vertex of the component, every adjacent edge of the link
has a unique lift. -/
theorem componentToLink_neighbors_bijective (q : s.ArcComponent root) :
    Function.Bijective (fun r : (s.componentGraph root).neighborSet q =>
      (⟨s.componentToLink atCorner r.val, (s.componentToLink atCorner).map_rel r.property⟩ :
        (LiftedCell.linkGraph v x).neighborSet (s.componentToLink atCorner q))) := by
  constructor
  · intro r u same
    have edgeEq : s.edge r.val.val = s.edge u.val.val :=
      congrArg (fun e => e.val.val) same
    have rAdj : s.arcGraph.Adj q.val r.val.val := r.property
    have uAdj : s.arcGraph.Adj q.val u.val.val := u.property
    obtain ⟨g,gu,gr⟩ := rAdj
    obtain ⟨h,hu,hr⟩ := uAdj
    have ef : (s.edge q.val).Incidence g.face := gu ▸ g.property
    have df : (s.edge r.val.val).Incidence g.face := gr ▸ s.other_incidence g
    have eh : (s.edge q.val).Incidence h.face := hu ▸ h.property
    have dh : (s.edge u.val.val).Incidence h.face := hr ▸ s.other_incidence h
    have different : s.edge q.val ≠ s.edge r.val.val := by
      rw [← gu, ← gr]
      exact (s.other_edge g).symm
    have faceEq := LiftedCell.same_triangle_of_common_edges ef df eh (edgeEq.symm ▸ dh) different
    have germEq : g = h := Subtype.ext (Prod.ext (gu.trans hu.symm) faceEq)
    exact Subtype.ext (Subtype.ext (gr.symm.trans (germEq ▸ hr)))
  · intro d
    obtain ⟨different,f,ef,df⟩ := d.property
    let g : Germ (LiftIncidence v A) s.edge := ⟨(q.val,f),ef⟩
    let r : s.ArcComponent root := ⟨(s.other g).vertex, q.property.trans (s.adj_other g).reachable⟩
    have rq : (s.componentGraph root).Adj q r := s.adj_other g
    have dr : (s.edge r.val).Incidence f := s.other_incidence g
    have edge_ne : d.val.val ≠ s.edge q.val :=
      fun eq => different (Subtype.ext eq.symm)
    have same := LiftedCell.eq_other_edge_at_corner ef dr df
      (atCorner q.val q.property) (atCorner r.val r.property) d.val.property (s.other_edge g) edge_ne
    exact ⟨⟨r,rq⟩, Subtype.ext (Subtype.ext same)⟩

private theorem component_reachable_of_walk {p q : P} (walk : s.arcGraph.Walk p q)
    (start : s.arcGraph.Reachable root p) :
    (s.componentGraph root).Reachable ⟨p,start⟩ ⟨q,start.trans walk.reachable⟩ := by
  induction walk with
  | nil => exact Reachable.refl _
  | cons adj _ ih =>
    have lifted : (s.componentGraph root).Adj ⟨_,start⟩ ⟨_,start.trans adj.reachable⟩ := adj
    exact lifted.reachable.trans (ih (start.trans adj.reachable))

private theorem component_reachable (p q : s.ArcComponent root) :
    (s.componentGraph root).Reachable p q := by
  obtain ⟨walk⟩ := p.property.symm.trans q.property
  exact s.component_reachable_of_walk walk p.property

private theorem exists_lift_of_link_walk {a b : LiftedCell.LinkVertex v x}
    (walk : (LiftedCell.linkGraph v x).Walk a b) (q : s.ArcComponent root)
    (start : s.componentToLink atCorner q = a) :
    ∃ r : s.ArcComponent root, s.componentToLink atCorner r = b := by
  induction walk generalizing q with
  | nil => exact ⟨q,start⟩
  | @cons startVertex next last adj tail ih =>
    have step : (LiftedCell.linkGraph v x).Adj (s.componentToLink atCorner q) next := by
      rw [start]
      exact adj
    obtain ⟨r,image⟩ := (s.componentToLink_neighbors_bijective atCorner q).2 ⟨next,step⟩
    exact ih r.val (congrArg Subtype.val image)

/-- The graph map is onto the entire link component containing the image
of the chosen pattern vertex. -/
theorem componentToLink_range (q : s.ArcComponent root) :
    range (s.componentToLink atCorner) =
      {d | (LiftedCell.linkGraph v x).Reachable (s.componentToLink atCorner q) d} := by
  ext d
  constructor
  · rintro ⟨r,rfl⟩
    exact (s.component_reachable q r).map (s.componentToLink atCorner)
  · rintro ⟨walk⟩
    exact s.exists_lift_of_link_walk atCorner walk q rfl

end NormalType

end WellNestedWordProblem.Geometry.NormalPattern
