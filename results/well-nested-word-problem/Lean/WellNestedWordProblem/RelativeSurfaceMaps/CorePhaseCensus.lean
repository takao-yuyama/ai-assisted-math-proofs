import WellNestedWordProblem.RelativeSurfaceMaps.CorePhaseCoordinates
import WellNestedWordProblem.RelativeSurfaceMaps.PrescribedCorePruning

/-! Each vertex of the folded core contains at most one occurrence of a
particular target turn. The exact number of occupied vertices is the
degree of the original family, phase by phase. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open Function WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets

noncomputable section

namespace PhaseTracks

variable {I J A E : Type} {target : I → FreeGroup E} {rim : J → FreeGroup A}
variable {f : Hom target rim} {word : I → Word E} {M : CoreModel f.hom.range}
variable (P : PhaseTracks f word M)

abbrev Over (i : I) := (j : {j : J // f.port j = i}) × Fin (f.degree j.val)

def lift (t : Tag word) (q : Over (f := f) t.1) : P.Visit :=
  ⟨q.1.val, P.position q.1.val (q.2, Fin.cast (congrArg (fun i => (word i).length)
    q.1.property.symm) t.2)⟩

theorem phase_lift (t : Tag word) (q : Over (f := f) t.1) :
    P.phase (P.lift t q) = t := by
  rcases t with ⟨i, k⟩
  rcases q with ⟨⟨j, eq⟩, n⟩
  cases eq
  simp [phase, lift]
  exact congrArg Prod.snd ((P.position j).symm_apply_apply (n,k))

theorem recover_lift (s : P.Visit) :
    ∃ q : Over (f := f) (P.phase s).1, P.lift (P.phase s) q = s := by
  rcases s with ⟨j, k⟩
  refine ⟨⟨⟨j, rfl⟩, ((P.position j).symm k).1⟩, ?_⟩
  exact congrArg (Sigma.mk j) ((P.position j).apply_symm_apply k)

theorem site_lift (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (t : Tag word) (q : Over (f := f) t.1) :
    M.site (P.vertex (P.lift t q)) =
      atSheet f.hom.range (f.turn q.1.val * target t.1 ^ (q.2.val : ℤ) *
        FreeGroup.mk ((word t.1).take t.2.val)) := by
  rcases t with ⟨i, k⟩
  rcases q with ⟨⟨j, eq⟩, n⟩
  cases eq
  exact P.site_at reads j n k

/-- Two laps over the same target turn cannot occupy one physical
vertex. Cancelling the shared prefix reduces this to the marked
double-coset and peripheral-power conditions of the source map. -/
theorem lift_vertex_injective (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬IsOfFinOrder (target i)) (t : Tag word) :
    Injective (fun q : Over (f := f) t.1 => P.vertex (P.lift t q)) := by
  rintro ⟨⟨j, pj⟩, n⟩ ⟨⟨k, pk⟩, m⟩ eq
  have hit := congrArg M.site eq
  rw [P.site_lift reads, P.site_lift reads] at hit
  change atSheet f.hom.range (f.turn j * target t.1 ^ (n.val : ℤ) *
      FreeGroup.mk ((word t.1).take t.2.val)) =
    atSheet f.hom.range (f.turn k * target t.1 ^ (m.val : ℤ) *
      FreeGroup.mk ((word t.1).take t.2.val)) at hit
  let step := travel f.hom.range (FreeGroup.mk ((word t.1).take t.2.val))
  have lap := step.injective (show step (atSheet f.hom.range (f.turn j * target t.1 ^ (n.val : ℤ))) =
    step (atSheet f.hom.range (f.turn k * target t.1 ^ (m.val : ℤ))) from hit)
  have source := prescribed_lap_disjoint f j k (pj.trans pk.symm) n.val m.val
    (by rw [pj, pk]; exact lap)
  subst k
  have index : n = m := prescribed_lap_injective f j (live _) (by rw [pj]; exact lap)
  exact congrArg (fun a : Fin (f.degree j) => (⟨⟨j, pj⟩, a⟩ : Over (f := f) t.1)) index

theorem separated (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬IsOfFinOrder (target i)) {s t : P.Visit}
    (site : P.vertex s = P.vertex t) (phase : P.phase s = P.phase t) : s = t := by
  obtain ⟨q, es⟩ := P.recover_lift s
  have ht : ∃ r : Over (f := f) (P.phase s).1, P.lift (P.phase s) r = t := by
    rw [phase]
    exact P.recover_lift t
  obtain ⟨r, et⟩ := ht
  rw [← es, ← et]
  have joined := ((congrArg P.vertex es).trans site).trans (congrArg P.vertex et).symm
  exact congrArg (P.lift (P.phase s)) (P.lift_vertex_injective reads live _ joined)

end PhaseTracks

namespace FreePairFamily

variable {I E : Type} {target : I → FreeGroup E} (S : FreePairFamily target)
variable {word : I → Word E} {M : (p : S.Parts) → CoreModel (S.map p).hom.range}
variable (P : (p : S.Parts) → PhaseTracks (S.map p) word (M p))

abbrev Occupied (t : Tag word) :=
  {v : (p : S.Parts) × (M p).V // ∃ s : (P v.1).Visit, (P v.1).vertex s = v.2 ∧ (P v.1).phase s = t}

/-- The vertices having a specified turn are enumerated, without
multiplicity, by the chosen marked laps across the entire family. -/
def occupiedEquiv (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬IsOfFinOrder (target i)) (t : Tag word) :
    S.PhaseVisits t.1 ≃ S.Occupied P t := by
  let atVertex (q : S.PhaseVisits t.1) : S.Occupied P t :=
    let p := q.1.val.1
    let r : PhaseTracks.Over (f := S.map p) t.1 := ⟨⟨q.1.val.2, q.1.property⟩, q.2⟩
    let v := (P p).lift t r
    ⟨⟨p, (P p).vertex v⟩, v, rfl, (P p).phase_lift t r⟩
  apply Equiv.ofBijective atVertex
  constructor
  · rintro ⟨⟨⟨p,j⟩, hj⟩, n⟩ ⟨⟨⟨q,k⟩, hk⟩, m⟩ same
    have part : p = q := congrArg (fun v : S.Occupied P t => v.val.1) same
    subst q
    have site : (P p).vertex ((P p).lift t ⟨⟨j,hj⟩,n⟩) =
        (P p).vertex ((P p).lift t ⟨⟨k,hk⟩,m⟩) :=
      (Sigma.mk.inj_iff.mp (congrArg Subtype.val same)).2.eq
    have sameLap := (P p).lift_vertex_injective reads live t site
    exact congrArg (fun r : PhaseTracks.Over (f := S.map p) t.1 =>
      (⟨⟨⟨p,r.1.val⟩,r.1.property⟩,r.2⟩ : S.PhaseVisits t.1)) sameLap
  · rintro ⟨⟨p,v⟩,s,located,rfl⟩
    obtain ⟨⟨⟨j, hj⟩, n⟩, eq⟩ := (P p).recover_lift s
    refine ⟨⟨⟨⟨p,j⟩,hj⟩,n⟩, Subtype.ext (congrArg (Sigma.mk p) ?_)⟩
    exact (congrArg (P p).vertex eq).trans located

theorem occupied_count (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬IsOfFinOrder (target i)) (t : Tag word) :
    Nat.card (S.Occupied P t) = S.sheets :=
  (Nat.card_congr (S.occupiedEquiv P reads live t).symm).trans (S.phase_visit_count t.1)

end FreePairFamily

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.separated
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.occupied_count
