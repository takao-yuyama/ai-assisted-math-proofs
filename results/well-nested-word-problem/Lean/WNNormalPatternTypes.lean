import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The combinatorics of a normal singular pattern. Each vertex lies on an
ambient edge. It supplies one germ of an arc in each incident triangle. The
pairing of these germs records the arcs with their multiplicities. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

variable {E F P Q : Type*} {inc : E → F → Prop}

abbrev IncidentFaces (inc : E → F → Prop) (e : E) := {f : F // inc e f}

abbrev Germ (inc : E → F → Prop) (edge : P → E) := {q : P × F // inc (edge q.1) q.2}

namespace Germ

variable {edge : P → E}

abbrev vertex (g : Germ inc edge) : P := g.val.1
abbrev face (g : Germ inc edge) : F := g.val.2

end Germ

/-- The pattern vertices can share an ambient edge. Each arc joins distinct
ambient edges of one triangle, as required by normality. -/
structure NormalType (inc : E → F → Prop) (P : Type*) where
  edge : P → E
  other : Germ inc edge → Germ inc edge
  other_other : Function.Involutive other
  other_face : ∀ g, (other g).face = g.face
  other_edge : ∀ g, edge (other g).vertex ≠ edge g.vertex

namespace NormalType

variable (s : NormalType inc P)

theorem other_ne (g : Germ inc s.edge) : s.other g ≠ g :=
  fun h => s.other_edge g (congrArg (fun k => s.edge k.vertex) h)

private def code (s : NormalType inc P) :
    Σ edges : P → E, Germ inc edges → Germ inc edges :=
  ⟨s.edge, s.other⟩

instance instFinite [Finite E] [Finite F] [Finite P] : Finite (NormalType inc P) := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite P
  let _ (edges : P → E) : Fintype (Germ inc edges) :=
    Fintype.ofInjective Subtype.val Subtype.val_injective
  let _ (edges : P → E) : Fintype (Germ inc edges → Germ inc edges) := by infer_instance
  exact Finite.of_injective code (by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    cases h
    rfl)

private def reindexGerm (e : Q ≃ P) : Germ inc (s.edge ∘ e) ≃ Germ inc s.edge where
  toFun g := ⟨(e g.vertex, g.face), g.property⟩
  invFun g := ⟨(e.symm g.vertex, g.face), by simpa only [Function.comp_apply,
    Equiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
  right_inv g := Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)

/-- Number or renumber the abstract vertices without changing incidences. -/
def reindex (e : Q ≃ P) : NormalType inc Q where
  edge := s.edge ∘ e
  other g := (s.reindexGerm e).symm (s.other (s.reindexGerm e g))
  other_other g := by
    simp only [Equiv.apply_symm_apply]
    rw [s.other_other (s.reindexGerm e g), Equiv.symm_apply_apply]
  other_face g := s.other_face (s.reindexGerm e g)
  other_edge g := by
    change s.edge (e (e.symm (s.other (s.reindexGerm e g)).vertex)) ≠ s.edge (e g.vertex)
    rw [Equiv.apply_symm_apply]
    exact s.other_edge (s.reindexGerm e g)

@[simp] theorem reindex_edge (e : Q ≃ P) (p : Q) : (s.reindex e).edge p = s.edge (e p) := rfl

/-- Renumbering the vertices induces the same renumbering of germs. -/
def reindexGermEquiv (e : Q ≃ P) : Germ inc (s.reindex e).edge ≃ Germ inc s.edge :=
  s.reindexGerm e

@[simp] theorem reindexGermEquiv_vertex (e : Q ≃ P) (g : Germ inc (s.reindex e).edge) :
    (s.reindexGermEquiv e g).vertex = e g.vertex := rfl

@[simp] theorem reindexGermEquiv_face (e : Q ≃ P) (g : Germ inc (s.reindex e).edge) :
    (s.reindexGermEquiv e g).face = g.face := rfl

theorem reindexGermEquiv_other (e : Q ≃ P) (g : Germ inc (s.reindex e).edge) :
    s.reindexGermEquiv e ((s.reindex e).other g) = s.other (s.reindexGermEquiv e g) :=
  (s.reindexGermEquiv e).apply_symm_apply _

/-- Agreement of edge labels and of the two coordinates of the mate
determines the normal type. -/
theorem eq_of_edge_eq_of_mate_eq {s t : NormalType inc P} (edges : s.edge = t.edge)
    (mates : ∀ (g : Germ inc s.edge) (h : Germ inc t.edge), g.val = h.val →
      (s.other g).val = (t.other h).val) : s = t := by
  cases s with
  | mk se so si sf sn =>
    cases t with
    | mk te tOther ti tf tn =>
      change se = te at edges
      subst te
      have same : so = tOther := funext fun g => Subtype.ext (mates g g rfl)
      subst tOther
      rfl

end NormalType

variable {E' F' : Type*} {inc' : E' → F' → Prop}

/-- The local incidence data of a simplicial covering. The triangles around
a lifted edge are in bijection with the triangles around its projection, and
the edges of each lifted triangle project injectively. -/
structure IncidenceCover (inc' : E' → F' → Prop) (inc : E → F → Prop) where
  edge : E' → E
  face : F' → F
  incidence : ∀ {e f}, inc' e f → inc (edge e) (face f)
  star_bijective : ∀ e, Function.Bijective
    (fun f : IncidentFaces inc' e => (⟨face f.val, incidence f.2⟩ : IncidentFaces inc (edge e)))
  edge_injective : ∀ f, Set.InjOn edge {e | inc' e f}

namespace IncidenceCover

variable (π : IncidenceCover inc' inc) (s : NormalType inc' P)

def mapGerm (g : Germ inc' s.edge) : Germ inc (π.edge ∘ s.edge) :=
  ⟨(g.vertex, π.face g.face), π.incidence g.property⟩

theorem mapGerm_bijective : Function.Bijective (π.mapGerm s) := by
  constructor
  · rintro ⟨⟨p, f⟩, hpf⟩ ⟨⟨q, g⟩, hqg⟩ eq
    have pq : p = q := congrArg Germ.vertex eq
    subst q
    have sameFace : π.face f = π.face g := congrArg Germ.face eq
    have localEq := (π.star_bijective (s.edge p)).1
      (a₁ := ⟨f, hpf⟩) (a₂ := ⟨g, hqg⟩) (Subtype.ext sameFace)
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val localEq))
  · rintro ⟨⟨p, f⟩, hpf⟩
    obtain ⟨⟨g, hpg⟩, eq⟩ := (π.star_bijective (s.edge p)).2 ⟨f, hpf⟩
    exact ⟨⟨(p,g), hpg⟩, Subtype.ext (Prod.ext rfl (congrArg Subtype.val eq))⟩

noncomputable def germEquiv : Germ inc' s.edge ≃ Germ inc (π.edge ∘ s.edge) :=
  Equiv.ofBijective (π.mapGerm s) (π.mapGerm_bijective s)

/-- Project a normal singular type while keeping the abstract vertices and
all arc germs. The projection may identify points of the pattern in the base. -/
noncomputable def project : NormalType inc P where
  edge := π.edge ∘ s.edge
  other g := π.germEquiv s (s.other ((π.germEquiv s).symm g))
  other_other g := by
    simp only [Equiv.symm_apply_apply]
    rw [s.other_other ((π.germEquiv s).symm g), Equiv.apply_symm_apply]
  other_face g := by
    let e := π.germEquiv s
    have h : g = e (e.symm g) := (e.apply_symm_apply g).symm
    conv_rhs => rw [h]
    change π.face (s.other (e.symm g)).face = π.face (e.symm g).face
    rw [s.other_face]
  other_edge g := by
    let e := π.germEquiv s
    have h : g = e (e.symm g) := (e.apply_symm_apply g).symm
    intro same
    conv_rhs at same => rw [h]
    change π.edge (s.edge (s.other (e.symm g)).vertex) = π.edge (s.edge (e.symm g).vertex) at same
    have first : inc' (s.edge (s.other (e.symm g)).vertex) (e.symm g).face := by
      rw [← s.other_face (e.symm g)]
      exact (s.other (e.symm g)).property
    exact s.other_edge _ (π.edge_injective _ first (e.symm g).property same)

@[simp] theorem project_edge (p : P) : (π.project s).edge p = π.edge (s.edge p) := rfl

end IncidenceCover

/-- Among any sequence of patterns of a fixed weight, an infinite subsequence
has constant projected type when the base complex is finite. -/
theorem exists_constant_projected_subsequence [Finite E] [Finite F] [Finite P]
    (π : IncidenceCover inc' inc) (s : ℕ → NormalType inc' P) :
    ∃ τ : NormalType inc P, ∃ sequence : ℕ → ℕ, StrictMono sequence ∧
      ∀ j, π.project (s (sequence j)) = τ := by
  obtain ⟨τ, infinite⟩ := Finite.exists_infinite_fiber (fun n => π.project (s n))
  have infiniteIndices : {n | π.project (s n) = τ}.Infinite := Set.infinite_coe_iff.mp infinite
  let sequence := Nat.nth (fun n => π.project (s n) = τ)
  exact ⟨τ, sequence, Nat.nth_strictMono infiniteIndices, fun _ => Nat.nth_mem_of_infinite infiniteIndices _⟩

end WellNestedWordProblem.Geometry.NormalPattern
