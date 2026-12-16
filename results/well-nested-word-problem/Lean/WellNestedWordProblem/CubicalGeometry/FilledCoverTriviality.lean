import WellNestedWordProblem.CubicalGeometry.FilledSquareTransport

/-! A connected covering of the filled orbit has one point in
each fibre. The proof trivializes the fibres along chosen
paths and uses trivial square-compatible orbit monodromy. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
open scoped Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

structure FilledFiberTransport where
  fiber : FilledOrbitVertex disc K→Type
  along : ∀ e : FilledOrbitGerm disc K,
    fiber (filledGermSource disc K e)≃fiber (filledGermTarget disc K e)

namespace FilledFiberTransport

variable {disc K} (D : FilledFiberTransport disc K)

abbrev Site := Σ x, D.fiber x

def step (e : FilledOrbitGerm disc K) (p : D.Site) : D.Site :=
  if h : p.1=filledGermSource disc K e then ⟨filledGermTarget disc K e,D.along e (h ▸ p.2)⟩ else p

theorem step_at_source (e : FilledOrbitGerm disc K) (a : D.fiber (filledGermSource disc K e)) :
    D.step e ⟨filledGermSource disc K e,a⟩=⟨filledGermTarget disc K e,D.along e a⟩ := by
  unfold step
  rw [dite_eq_left rfl]

theorem step_base (e : FilledOrbitGerm disc K) (p : D.Site) (source : p.1=filledGermSource disc K e) :
    (D.step e p).1=filledGermTarget disc K e := by
  rw [step,dite_eq_left source]

structure Compatible : Prop where
  inverse : ∀ e (a : D.fiber (filledGermSource disc K e)),
    D.step (reverseFilledGerm disc K e) (D.step e ⟨_,a⟩)=⟨_,a⟩
  square : ∀ {e f g h},FilledSquare disc K e f g h → ∀ a : D.fiber (filledGermSource disc K e),
    D.step f (D.step e ⟨_,a⟩)=D.step h (D.step g ⟨_,a⟩)

inductive Path : D.Site→D.Site→List (FilledOrbitGerm disc K)→Prop
  | nil (x) : Path x x []
  | cons (e) {x y p} : x.1=filledGermSource disc K e → Path (D.step e x) y p→ Path x y (e::p)

theorem path_projects {x y : D.Site} {p : List (FilledOrbitGerm disc K)} (path : D.Path x y p) :
    FilledGermPath disc K x.1 y.1 p := by
  induction path with
  | nil x => exact .nil _
  | cons e source path ih =>
    have target := D.step_base e _ source
    rw [source]
    exact .cons e (target ▸ ih)

private theorem fibre_equiv_of_adj {x y : FilledOrbitVertex disc K} (adj : FilledOrbitAdj disc K x y) :
    Nonempty (D.fiber x≃D.fiber y) := by
  obtain ⟨e,rfl,rfl⟩ := filled_adjacency_has_germ disc K adj
  exact ⟨D.along e⟩

private theorem fibre_equiv_of_walk (loops : CubicalOrbitLoops seeds disc K) {x y : FilledOrbitVertex disc K}
    (p : (filledOrbitGraph disc K loops).Walk x y) : Nonempty (D.fiber x≃D.fiber y) := by
  induction p with
  | nil => exact ⟨Equiv.refl _⟩
  | cons adj _ ih =>
    obtain ⟨first⟩ := D.fibre_equiv_of_adj adj
    obtain ⟨later⟩ := ih
    exact ⟨first.trans later⟩

private def charts (loops : CubicalOrbitLoops seeds disc K) (o x : FilledOrbitVertex disc K) :
    D.fiber o≃D.fiber x :=
  (D.fibre_equiv_of_walk loops ((filled_orbit_graph_connected disc K loops) o x).some).some

variable {o : FilledOrbitVertex disc K} (chart : ∀ x,D.fiber o≃D.fiber x)

def readSite (p : D.Site) : D.fiber o :=
  (chart p.1).symm p.2

private def readForward (e : FilledOrbitGerm disc K) : Equiv.Perm (D.fiber o) :=
  (chart (filledGermSource disc K e)).trans ((D.along e).trans (chart (filledGermTarget disc K e)).symm)

private theorem read_step (e : FilledOrbitGerm disc K) (p : D.Site) (source : p.1=filledGermSource disc K e) :
    D.readSite chart (D.step e p)=D.readForward chart e (D.readSite chart p) := by
  obtain ⟨x,a⟩ := p
  change x=filledGermSource disc K e at source
  subst x
  rw [step_at_source]
  change _=(chart (filledGermTarget disc K e)).symm
    (D.along e (chart (filledGermSource disc K e) ((chart (filledGermSource disc K e)).symm a)))
  rw [Equiv.apply_symm_apply]
  rfl

private theorem read_at_chart (x : FilledOrbitVertex disc K) (u : D.fiber o) :
    D.readSite chart ⟨x,chart x u⟩=u :=
  (chart x).symm_apply_apply u

private def squareReading (valid : D.Compatible) : FilledSquareReading (B:=Equiv.Perm (D.fiber o)) disc K where
  read e := (D.readForward chart e).symm
  inverse := by
    intro e
    have double (u : D.fiber o) : D.readForward chart (reverseFilledGerm disc K e)
        (D.readForward chart e u)=u := by
      let a : D.Site := ⟨filledGermSource disc K e,chart _ u⟩
      have start := D.read_at_chart chart (filledGermSource disc K e) u
      have finish := congrArg (D.readSite chart) (valid.inverse e a.2)
      change D.readSite chart (D.step (reverseFilledGerm disc K e) (D.step e a))=D.readSite chart a at finish
      rw [D.read_step chart _ _ ((D.step_base e a rfl).trans (filled_germ_reverse_source disc K e).symm),
        D.read_step chart e a rfl] at finish
      rw [show D.readSite chart a=u from start] at finish
      exact finish
    have inverse : D.readForward chart (reverseFilledGerm disc K e)=(D.readForward chart e).symm := by
      ext u
      simpa only [Equiv.apply_symm_apply] using double ((D.readForward chart e).symm u)
    rw [inverse]
    rfl
  square := by
    intro e f g h sq
    have ⟨source,_,toF,toH⟩ := filled_square_source_tip_agreement disc K sq
    apply inv_injective
    change ((D.readForward chart e).symm*(D.readForward chart f).symm)⁻¹=
      ((D.readForward chart g).symm*(D.readForward chart h).symm)⁻¹
    rw [mul_inv_rev,mul_inv_rev]
    ext u
    change D.readForward chart f (D.readForward chart e u)=D.readForward chart h (D.readForward chart g u)
    let a : D.Site := ⟨filledGermSource disc K e,chart _ u⟩
    have walk := congrArg (D.readSite chart) (valid.square sq a.2)
    change D.readSite chart (D.step f (D.step e a))=D.readSite chart (D.step h (D.step g a)) at walk
    rw [D.read_step chart f _ ((D.step_base e a rfl).trans toF),
      D.read_step chart h _ ((D.step_base g a source).trans toH),
      D.read_step chart e a rfl,D.read_step chart g a source,
      show D.readSite chart a=u from D.read_at_chart chart _ u] at walk
    exact walk

private theorem read_path (valid : D.Compatible) {x y : D.Site} {s : List (FilledOrbitGerm disc K)}
    (path : D.Path x y s) :
    (s.map (D.squareReading chart valid).read).prod (D.readSite chart y)=D.readSite chart x := by
  induction path with
  | nil x => rfl
  | cons e source rest ih =>
    change (D.readForward chart e).symm
      (((_ : List (Equiv.Perm (D.fiber o))).prod) (D.readSite chart _))=_
    rw [ih,D.read_step chart e _ source,(D.readForward chart e).symm_apply_apply]

/-- If every two sites can be joined by a lifted path, each
fibre has at most one site. The path can use the directed
germs of the base even when the endpoint graph forgets them. -/
theorem connected_projection_injective (loops : CubicalOrbitLoops seeds disc K)
    (valid : D.Compatible) (connected : ∀ x y : D.Site,∃ p,D.Path x y p) :
    Function.Injective (Sigma.fst (β:=D.fiber)) := by
  intro x y same
  obtain ⟨p,path⟩ := connected x y
  let chart := D.charts loops x.1
  have projected := D.path_projects path
  rw [←same] at projected
  have closed := filled_germ_reading_loop disc K loops (D.squareReading chart valid) projected
  have reads := D.read_path chart valid path
  rw [closed] at reads
  change D.readSite chart y=D.readSite chart x at reads
  obtain ⟨a,s⟩ := x
  obtain ⟨b,t⟩ := y
  change a=b at same
  subst b
  have eq := (chart a).symm.injective reads
  exact congrArg (Sigma.mk a) eq.symm

end FilledFiberTransport

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledFiberTransport.connected_projection_injective
