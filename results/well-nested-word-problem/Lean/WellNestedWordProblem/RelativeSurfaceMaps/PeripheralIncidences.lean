import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalCompetitors

/-! A graph read by marked peripheral cycles, with their labelled turns
and the two physical darts of every turn. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

/-- A finite graph with closed peripheral traces. A target turn occurs
at most once at a given vertex; the darts themselves may have the same
label. -/
structure PeripheralGraph {I E : Type} (w : Multiword I E) where
  V : Type
  E' : Type
  Visit : Type
  [finiteV : Finite V]
  [finiteE : Finite E']
  src : E' → V
  dst : E' → V
  label : E' → E
  next : Equiv.Perm Visit
  dart : Visit → Lit E'
  phase : Visit → Tag w
  step : ∀ s, initialEnd src dst (flip (dart s)) = initialEnd src dst (dart (next s))
  phase_next : ∀ s, phase (next s) = cyclicNext w (phase s)
  dart_label : ∀ s, (label (dart s).1, (dart s).2) = cyclicDir w (phase s)
  separated : ∀ {s t}, initialEnd src dst (dart s) = initialEnd src dst (dart t) → phase s = phase t → s = t

attribute [instance] PeripheralGraph.finiteV PeripheralGraph.finiteE

namespace PeripheralGraph

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

abbrev vertex (s : G.Visit) := initialEnd G.src G.dst (G.dart s)

abbrev dartLabel (a : Lit G.E') : Direction E := (G.label a.1, a.2)

theorem label_flip (a : Lit G.E') : G.dartLabel (flip a) = opposite (G.dartLabel a) := rfl

theorem phase_prev (s : G.Visit) : G.phase (G.next.symm s) = (cyclicNext w).symm (G.phase s) := by
  apply (cyclicNext w).injective
  rw [← G.phase_next, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def flagDart : Flag G.Visit → Lit G.E'
  | (s,true) => G.dart s
  | (s,false) => flip (G.dart (G.next.symm s))

theorem flag_origin (f : Flag G.Visit) : initialEnd G.src G.dst (G.flagDart f) = G.vertex f.1 := by
  rcases f with ⟨s,b⟩
  cases b
  · change initialEnd G.src G.dst (flip (G.dart (G.next.symm s))) = G.vertex s
    rw [G.step, Equiv.apply_symm_apply]
  · rfl

theorem flag_label (f : Flag G.Visit) :
    G.dartLabel (G.flagDart f) = turnGerm (cyclicNext w) (cyclicDir w) (G.phase f.1,f.2) := by
  rcases f with ⟨s,b⟩
  cases b
  · change G.dartLabel (flip (G.dart (G.next.symm s))) =
      opposite (cyclicDir w ((cyclicNext w).symm (G.phase s)))
    rw [G.label_flip]
    exact congrArg opposite ((G.dart_label _).trans (congrArg (cyclicDir w) (G.phase_prev s)))
  · exact G.dart_label _

theorem flag_cross (f : Flag G.Visit) :
    G.flagDart (cross G.next f) = flip (G.flagDart f) := by
  rcases f with ⟨s,b⟩
  cases b
  · change G.dart (G.next.symm s) = flip (flip (G.dart (G.next.symm s)))
    cases G.dart (G.next.symm s) with | mk e b => cases b <;> rfl
  · change flip (G.dart (G.next.symm (G.next s))) = flip (G.dart s)
    rw [Equiv.symm_apply_apply]

theorem phase_cross (f : Flag G.Visit) :
    (G.phase (cross G.next f).1, (cross G.next f).2) =
      cross (cyclicNext w) (G.phase f.1,f.2) := by
  rcases f with ⟨s,b⟩
  cases b
  · exact congrArg (fun t => (t,true)) (G.phase_prev _)
  · exact congrArg (fun t => (t,false)) (G.phase_next _)

/-- The actual darts appearing in turns based at this vertex. -/
abbrev Darts (v : G.V) :=
  {a : Lit G.E' // ∃ f : Flag G.Visit, G.vertex f.1 = v ∧ G.flagDart f = a}

theorem dart_origin (v : G.V) (a : G.Darts v) : initialEnd G.src G.dst a.val = v := by
  obtain ⟨f, site, eq⟩ := a.property
  rw [← eq]
  exact (G.flag_origin f).trans site

theorem dart_mate (v : G.V) (a : G.Darts v) :
    ∃ f : Flag G.Visit, G.vertex f.1 = initialEnd G.src G.dst (flip a.val) ∧
      G.flagDart f = flip a.val := by
  obtain ⟨f, _, eq⟩ := a.property
  have mate := (G.flag_cross f).trans (congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip eq)
  refine ⟨cross G.next f, ?_, mate⟩
  exact (G.flag_origin _).symm.trans (congrArg (initialEnd G.src G.dst) mate)

section Local

variable [Fintype I]

noncomputable def used (v : G.V) : Finset (Tag w) := by
  classical
  exact Finset.univ.filter (fun t => ∃ s : G.Visit, G.vertex s = v ∧ G.phase s = t)

theorem mem_used {v : G.V} {t : Tag w} :
    t ∈ G.used v ↔ ∃ s : G.Visit, G.vertex s = v ∧ G.phase s = t := by
  classical
  simp [used]

noncomputable def visitOf (v : G.V) (t : Tag w) (h : t ∈ G.used v) : G.Visit :=
  (G.mem_used.mp h).choose

theorem visit_site (v : G.V) (t : Tag w) (h : t ∈ G.used v) :
    G.vertex (G.visitOf v t h) = v := (G.mem_used.mp h).choose_spec.1

theorem visit_phase (v : G.V) (t : Tag w) (h : t ∈ G.used v) :
    G.phase (G.visitOf v t h) = t := (G.mem_used.mp h).choose_spec.2

theorem visit_eq (v : G.V) (t : Tag w) (h : t ∈ G.used v)
    (s : G.Visit) (site : G.vertex s = v) (phase : G.phase s = t) :
    G.visitOf v t h = s :=
  G.separated ((G.visit_site v t h).trans site.symm) ((G.visit_phase v t h).trans phase.symm)

noncomputable def owner (v : G.V) (f : Active (G.used v)) : G.Darts v :=
  ⟨G.flagDart (G.visitOf v f.val.1 f.property,f.val.2),
    ⟨G.visitOf v f.val.1 f.property,f.val.2⟩, G.visit_site v f.val.1 f.property, rfl⟩

theorem owner_full (v : G.V) : Function.Surjective (G.owner v) := by
  rintro ⟨a,⟨s,b⟩,at_,eq⟩
  let h : G.phase s ∈ G.used v := G.mem_used.mpr ⟨s,at_,rfl⟩
  refine ⟨⟨(G.phase s,b),h⟩, Subtype.ext ?_⟩
  change G.flagDart (G.visitOf v (G.phase s) h,b) = a
  rw [G.visit_eq v (G.phase s) h s at_ rfl]
  exact eq

/-- The Whitehead graph at a physical vertex, retaining every labelled
turn and both of its endpoints. -/
noncomputable def localPiece (v : G.V) : LocalPiece (turnGerm (cyclicNext w) (cyclicDir w)) where
  used := G.used v
  V := G.Darts v
  owner := G.owner v
  full := G.owner_full v
  imageGerm := fun a => G.dartLabel a.val
  maps_to f := by
    change G.dartLabel (G.flagDart (G.visitOf v f.val.1 f.property,f.val.2)) =
      turnGerm (cyclicNext w) (cyclicDir w) f.val
    rw [G.flag_label, G.visit_phase]

end Local
end PeripheralGraph
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.flag_cross
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.phase_cross
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.owner_full
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.localPiece
