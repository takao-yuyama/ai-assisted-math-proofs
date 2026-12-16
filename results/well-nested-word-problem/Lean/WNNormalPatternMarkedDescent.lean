import WNNormalPatternRealization

/-! An embedded normal type descends along a covering when its marked
edges are saturated in each fibre. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set WNExternal.OpenAI.Polyhedron

namespace LiftedCell

variable {V G A B : Type*} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A] [MulAction Gᵐᵒᵖ B]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (q : A → B)
variable (action : ∀ (g : G) (x : A), q (Voltage.rightAct g x) = Voltage.rightAct g (q x))

/-- Change the sheets by a map of right (G)-sets. -/
def mapSheet {k : ℕ} (c : LiftedCell v A k) : LiftedCell v B k where
  base := c.base
  sheet := q ∘ c.sheet
  coherent i j := (congrArg q (c.coherent i j)).trans (action _ _)

theorem mapSheet_incidence {k l : ℕ} {e : LiftedCell v A k} {f : LiftedCell v A l}
    (h : e.Incidence f) : (e.mapSheet q action).Incidence (f.mapSheet q action) :=
  ⟨h.base_subset, fun i => congrArg q (h.sheet_eq i)⟩

/-- An equivariant sheet projection induces a bijection of the triangle
stars at each lifted edge. -/
noncomputable def sheetIncidenceCover (v : Voltage K G) :
    IncidenceCover (LiftIncidence v A) (LiftIncidence v B) where
  edge := mapSheet q action
  face := mapSheet q action
  incidence := mapSheet_incidence q action
  star_bijective e := by
    constructor
    · intro f g same
      exact Subtype.ext (eq_of_incident_same_base (by decide) f.property g.property
        (congrArg (fun t => t.val.base) same))
    · rintro ⟨f,h⟩
      let f' := e.extend (by decide) f.base h.base_subset
      have he : e.Incidence f' := e.incidence_extend (by decide) f.base h.base_subset
      exact ⟨⟨f',he⟩, Subtype.ext
        (eq_of_incident_same_base (by decide) (mapSheet_incidence q action he) h rfl)⟩
  edge_injective _ := fun _ h _ h' same =>
    eq_of_same_base_incident (by decide) h h' (congrArg (fun c : LiftedCell v B 2 => c.base) same)

theorem exists_incident_preimage {f : LiftedCell v A 3} {e : LiftedCell v B 2}
    (incident : e.Incidence (f.mapSheet q action)) :
    ∃ c : LiftedCell v A 2, c.Incidence f ∧ c.mapSheet q action = e := by
  let c : LiftedCell v A 2 :=
    ⟨e.base, fun i => f.sheet ⟨i.val,incident.base_subset i.property⟩,
      fun i j => f.coherent ⟨i.val,incident.base_subset i.property⟩ ⟨j.val,incident.base_subset j.property⟩⟩
  have inc : c.Incidence f := ⟨incident.base_subset, fun _ => rfl⟩
  exact ⟨c, inc, eq_of_same_base_incident (by decide) (mapSheet_incidence q action inc) incident rfl⟩

end LiftedCell

section MarkedEdges

variable {E F : Type*} {inc : E → F → Prop}
variable {marked : Set E}
variable (pairs : ∀ (e : marked) (f : F), inc e.val f → ∃! d : marked, inc d.val f ∧ d ≠ e)

private noncomputable def pairedGerm (g : Germ inc (Subtype.val : marked → E)) :
    Germ inc (Subtype.val : marked → E) :=
  let mate := pairs g.vertex g.face g.property
  ⟨(mate.choose, g.face), mate.choose_spec.1.1⟩

private theorem pairedGerm_ne (g : Germ inc (Subtype.val : marked → E)) :
    (pairedGerm pairs g).vertex ≠ g.vertex := (pairs g.vertex g.face g.property).choose_spec.1.2

/-- An edge set meeting each incident triangle in two sides defines
the embedded normal type on those edges. -/
noncomputable def markedNormalType : NormalType inc marked where
  edge := Subtype.val
  other := pairedGerm pairs
  other_other g := by
    let d := pairedGerm pairs g
    have back := (pairs d.vertex d.face d.property).choose_spec.2 g.vertex
      ⟨g.property, (pairedGerm_ne pairs g).symm⟩
    exact Subtype.ext (Prod.ext back.symm rfl)
  other_face _ := rfl
  other_edge g same := pairedGerm_ne pairs g (Subtype.ext same)

end MarkedEdges

namespace IncidenceCover

variable {E F E' F' P : Type*} {inc : E → F → Prop} {inc' : E' → F' → Prop}
variable (π : IncidenceCover inc' inc) (s : NormalType inc' P)

private theorem descend_pairs
    (saturated : ∀ e, π.edge e ∈ Set.range (π.edge ∘ s.edge) → e ∈ Set.range s.edge)
    (sidesOnto : ∀ f d, inc d (π.face f) → ∃ e, inc' e f ∧ π.edge e = d)
    (uniqueOther : ∀ (g : Germ inc' s.edge) q, inc' (s.edge q) g.face → q ≠ g.vertex →
      q = (s.other g).vertex) :
    ∀ (e : Set.range (π.edge ∘ s.edge)) f, inc e.val f →
      ∃! d : Set.range (π.edge ∘ s.edge), inc d.val f ∧ d ≠ e := by
  rintro ⟨e, p, rfl⟩ f h
  obtain ⟨⟨f',hf'⟩,hit⟩ := (π.star_bijective (s.edge p)).surjective ⟨f,h⟩
  have hface : π.face f' = f := congrArg Subtype.val hit
  let g : Germ inc' s.edge := ⟨(p,f'),hf'⟩
  let mate := s.other g
  have otherInc : inc' (s.edge mate.vertex) f' := by
    change inc' (s.edge (s.other g).vertex) g.face
    rw [← s.other_face g]
    exact mate.property
  refine ⟨⟨π.edge (s.edge mate.vertex), mate.vertex, rfl⟩, ⟨hface ▸ π.incidence otherInc, ?_⟩, ?_⟩
  · intro same
    exact s.other_edge g (π.edge_injective f' otherInc hf' (congrArg Subtype.val same))
  · rintro ⟨d,hd⟩ ⟨incident,different⟩
    obtain ⟨e',he',maps⟩ := sidesOnto f' d (hface.symm ▸ incident)
    obtain ⟨r,hr⟩ := saturated e' (maps.symm ▸ hd)
    have distinct : r ≠ g.vertex := by
      intro eq
      apply different
      exact Subtype.ext (maps.symm.trans (congrArg π.edge (hr.symm.trans (congrArg s.edge eq))))
    have partner := uniqueOther g r (hr.symm ▸ he') distinct
    exact Subtype.ext (maps.symm.trans (congrArg π.edge (hr.symm.trans (congrArg s.edge partner))))

/-- Descend a saturated set of pattern edges. Projection commutes with the
germ pairing, so transverse orientations of the target pull back. -/
theorem exists_descended_pattern
    (saturated : ∀ e, π.edge e ∈ Set.range (π.edge ∘ s.edge) → e ∈ Set.range s.edge)
    (sidesOnto : ∀ f d, inc d (π.face f) → ∃ e, inc' e f ∧ π.edge e = d)
    (uniqueOther : ∀ (g : Germ inc' s.edge) q, inc' (s.edge q) g.face → q ≠ g.vertex →
      q = (s.other g).vertex) :
    ∃ t : NormalType inc (Set.range (π.edge ∘ s.edge)), (∀ p, t.edge p = p.val) ∧
      ∀ g : Germ inc' s.edge, ∃ h : Germ inc t.edge,
        h.vertex.val = π.edge (s.edge g.vertex) ∧
          (t.other h).vertex.val = π.edge (s.edge (s.other g).vertex) := by
  let pairs := π.descend_pairs s saturated sidesOnto uniqueOther
  let t := markedNormalType pairs
  refine ⟨t, fun _ => rfl, fun g => ?_⟩
  let p : Set.range (π.edge ∘ s.edge) := ⟨π.edge (s.edge g.vertex), g.vertex, rfl⟩
  let h : Germ inc t.edge := ⟨(p, π.face g.face), π.incidence g.property⟩
  let r : Set.range (π.edge ∘ s.edge) := ⟨π.edge (s.edge (s.other g).vertex), (s.other g).vertex, rfl⟩
  have inside : inc' (s.edge (s.other g).vertex) g.face := by
    rw [← s.other_face g]
    exact (s.other g).property
  have different : r ≠ p := fun eq => s.other_edge g
    (π.edge_injective g.face inside g.property (congrArg Subtype.val eq))
  refine ⟨h, rfl, ?_⟩
  exact congrArg Subtype.val
    ((pairs p h.face h.property).choose_spec.2 r ⟨π.incidence inside, different⟩).symm

end IncidenceCover

end WellNestedWordProblem.Geometry.NormalPattern

#print axioms WellNestedWordProblem.Geometry.NormalPattern.LiftedCell.sheetIncidenceCover
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IncidenceCover.exists_descended_pattern
