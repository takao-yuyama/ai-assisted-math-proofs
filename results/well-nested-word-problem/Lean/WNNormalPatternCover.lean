import WNNormalPatternTypes
import WNPolyhedronCoverCoordinates

/-! Incidences of simplices in a voltage cover. A lifted simplex records the
sheet of every vertex, with the sheets related by the edge labels. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open WNExternal.OpenAI.Polyhedron
open scoped Topology

variable {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}

abbrev Cell (K : AbstractSimplicialComplex V) (k : ℕ) :=
  {s : Finset V // s ∈ K.faces ∧ s.card = k}

def cellIncidence (e : Cell K 2) (f : Cell K 3) : Prop := e.val ⊆ f.val

private noncomputable def cellVertex {k : ℕ} (c : Cell K k) (hk : 0 < k) : c.val :=
  ⟨(Finset.card_pos.mp (c.property.2.symm ▸ hk)).choose,
    (Finset.card_pos.mp (c.property.2.symm ▸ hk)).choose_spec⟩

variable {G A : Type*} [Group G] [MulAction Gᵐᵒᵖ A]

structure LiftedCell (v : Voltage K G) (A : Type*) [MulAction Gᵐᵒᵖ A] (k : ℕ) where
  base : Cell K k
  sheet : base.val → A
  coherent : ∀ i j : base.val, sheet j = Voltage.rightAct (v.value i.val j.val) (sheet i)

namespace LiftedCell

variable (v : Voltage K G)

private theorem three_face {k : ℕ} (c : Cell K k) (i j l : c.val) :
    ({i.val,j.val,l.val} : Finset V) ∈ K.faces := by
  refine (K.isRelLowerSet_faces c.property.1).2 ?_ (by simp)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact i.property
  · exact j.property
  · exact l.property

/-- A vertex of a simplex and its sheet determine the entire lift. -/
def atSheet {k : ℕ} (c : Cell K k) (root : c.val) (s : A) : LiftedCell v A k where
  base := c
  sheet i := Voltage.rightAct (v.value root.val i.val) s
  coherent i j := by
    rw [← Voltage.rightAct_mul, v.triangle root.val i.val j.val (three_face c root i j)]

@[simp] theorem atSheet_root {k : ℕ} (c : Cell K k) (i : c.val) (s : A) :
    (atSheet v c i s).sheet i = s := by
  change Voltage.rightAct (v.value i.val i.val) s = s
  rw [v.self, Voltage.rightAct_one]

variable {v}

theorem eq_of_base_and_sheet {k : ℕ} {c d : LiftedCell v A k} (base : c.base = d.base)
    {i : V} (hi : i ∈ c.base.val) (hi' : i ∈ d.base.val)
    (sheet : c.sheet ⟨i, hi⟩ = d.sheet ⟨i, hi'⟩) : c = d := by
  cases c with
  | mk c f hf =>
    cases d with
    | mk d g hg =>
      change c = d at base
      subst d
      change f ⟨i, hi⟩ = g ⟨i, hi'⟩ at sheet
      have eq : f = g := by
        funext j
        rw [hf ⟨i, hi⟩ j, hg ⟨i, hi'⟩ j, sheet]
      subst g
      rfl

/-- The smaller lifted cell is a face of the larger one when its base is a
face and the sheets agree at its vertices. -/
def Incidence {k l : ℕ} (e : LiftedCell v A k) (f : LiftedCell v A l) : Prop :=
  ∃ inc : e.base.val ⊆ f.base.val, ∀ i : e.base.val,
    f.sheet ⟨i.val, inc i.property⟩ = e.sheet i

theorem Incidence.base_subset {k l : ℕ} {e : LiftedCell v A k} {f : LiftedCell v A l}
    (inc : e.Incidence f) : e.base.val ⊆ f.base.val := inc.choose

theorem Incidence.sheet_eq {k l : ℕ} {e : LiftedCell v A k} {f : LiftedCell v A l}
    (inc : e.Incidence f) (i : e.base.val) :
    f.sheet ⟨i.val, inc.base_subset i.property⟩ = e.sheet i := inc.choose_spec i

theorem eq_of_incident_same_base {k l : ℕ} (hk : 0 < k) {e : LiftedCell v A k}
    {f g : LiftedCell v A l} (ef : e.Incidence f) (eg : e.Incidence g) (base : f.base = g.base) :
    f = g := by
  let i := cellVertex e.base hk
  exact eq_of_base_and_sheet base (ef.base_subset i.property) (eg.base_subset i.property)
    ((ef.sheet_eq i).trans (eg.sheet_eq i).symm)

theorem eq_of_same_base_incident {k l : ℕ} (hk : 0 < k) {e d : LiftedCell v A k}
    {f : LiftedCell v A l} (ef : e.Incidence f) (df : d.Incidence f) (base : e.base = d.base) :
    e = d := by
  let i := cellVertex e.base hk
  have hd : i.val ∈ d.base.val := by rw [← base]; exact i.property
  exact eq_of_base_and_sheet base i.property hd ((ef.sheet_eq i).symm.trans (df.sheet_eq ⟨i.val, hd⟩))

/-- The lift of an incident base simplex through a specified nonempty lifted face. -/
noncomputable def extend {k l : ℕ} (e : LiftedCell v A k) (hk : 0 < k) (f : Cell K l)
    (inc : e.base.val ⊆ f.val) : LiftedCell v A l :=
  let i := cellVertex e.base hk
  atSheet v f ⟨i.val, inc i.property⟩ (e.sheet i)

@[simp] theorem extend_base {k l : ℕ} (e : LiftedCell v A k) (hk : 0 < k) (f : Cell K l)
    (inc : e.base.val ⊆ f.val) : (e.extend hk f inc).base = f := rfl

theorem incidence_extend {k l : ℕ} (e : LiftedCell v A k) (hk : 0 < k) (f : Cell K l)
    (inc : e.base.val ⊆ f.val) : e.Incidence (e.extend hk f inc) :=
  ⟨inc, fun j => (e.coherent (cellVertex e.base hk) j).symm⟩

/-- The incidence cover is induced by forgetting the sheet labels. -/
noncomputable def incidenceCover (v : Voltage K G) (A : Type*) [MulAction Gᵐᵒᵖ A] :
    IncidenceCover (fun (e : LiftedCell v A 2) (f : LiftedCell v A 3) => e.Incidence f)
      (cellIncidence (K := K)) where
  edge := LiftedCell.base
  face := LiftedCell.base
  incidence := Incidence.base_subset
  star_bijective e := by
    constructor
    · intro f g same
      exact Subtype.ext (eq_of_incident_same_base (by decide) f.property g.property
        (congrArg Subtype.val same))
    · rintro ⟨f, inc⟩
      exact ⟨⟨e.extend (by decide) f inc, e.incidence_extend (by decide) f inc⟩, rfl⟩
  edge_injective f := by
    intro e ef d df base
    exact eq_of_same_base_incident (by decide) ef df base

section Realization

variable [Fintype V] [TopologicalSpace A] [DiscreteTopology A]

/-- Realize a lifted face using the same chart maps as the coset cover. -/
noncomputable def realization {k : ℕ} (c : LiftedCell v A k) (hk : 0 < k) :
    C(simplex c.base.val, v.TotalSpace (A := A)) :=
  let i := cellVertex c.base hk
  v.liftFace c.base.property.1 i.property (c.sheet i)

theorem sheetAt_realization {k : ℕ} (c : LiftedCell v A k) (hk : 0 < k)
    (p : simplex c.base.val) (j : c.base.val) :
    v.sheetAt (c.realization hk p) j.val = c.sheet j := by
  rw [realization, v.sheetAt_liftFace]
  · exact (c.coherent (cellVertex c.base hk) j).symm
  · exact j.property

theorem realization_incidence {k l : ℕ} {e : LiftedCell v A k} {f : LiftedCell v A l}
    (hk : 0 < k) (hl : 0 < l) (inc : e.Incidence f)
    (p : simplex e.base.val) (q : simplex f.base.val) (same : p.val = q.val) :
    e.realization hk p = f.realization hl q := by
  have base : (e.realization hk p).1 = (f.realization hl q).1 := Subtype.ext same
  obtain ⟨i, hi⟩ := exists_positive K (e.realization hk p).1
  have inEdge : i ∈ e.base.val := mem_face_of_openStar hi p.property
  apply v.eq_of_base_and_sheet hi base
  exact (e.sheetAt_realization hk p ⟨i,inEdge⟩).trans
    ((inc.sheet_eq ⟨i,inEdge⟩).symm.trans
      (f.sheetAt_realization hl q ⟨i,inc.base_subset inEdge⟩).symm)

theorem affineExtension_realization_path {k : ℕ} (c : LiftedCell v A k) (hk : 0 < k)
    (value : V × A → ℝ) (p q : simplex c.base.val) (t : unitInterval) :
    v.affineExtension value (c.realization hk (simplexPath p q t)) =
      (1-(t : ℝ)) * v.affineExtension value (c.realization hk p) +
        (t : ℝ) * v.affineExtension value (c.realization hk q) :=
  let i := cellVertex c.base hk
  v.affineExtension_liftFace_path c.base.property.1 i.property (c.sheet i) value p q t

end Realization

end LiftedCell

end WellNestedWordProblem.Geometry.NormalPattern
