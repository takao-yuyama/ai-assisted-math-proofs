import WellNestedWordProblem.AnnulusSplitting.PatternErasure
import WNNormalPatternDegeneration
import WellNestedWordProblem.AnnulusSplitting.NormalArcCrossing

/-! Least-complexity normal patterns that do not admit a transverse orientation. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set SimpleGraph WNExternal.OpenAI.Polyhedron

variable {V G A P : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

namespace NormalType

variable (s : NormalType (LiftIncidence v A) P)

/-- A normal pattern is noncoorientable when no assignment of transverse signs
respects every edge and arc. -/
def Noncoorientable : Prop := ¬ ∃ sign, s.Coorientation sign

theorem coorientation_of_reindex {Q : Type} (e : Q ≃ P) {sign : Q → V → ℤ}
    (orient : (s.reindex e).Coorientation sign) : s.Coorientation (fun p => sign (e.symm p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p i hi
    apply orient.unit (e.symm p)
    simpa only [reindex_edge, Equiv.apply_symm_apply] using hi
  · intro p i j hi hj different
    apply orient.reverse (e.symm p) _ _ different
    · simpa only [reindex_edge, Equiv.apply_symm_apply] using hi
    · simpa only [reindex_edge, Equiv.apply_symm_apply] using hj
  · intro g i hi hj
    let h : Germ (LiftIncidence v A) (s.reindex e).edge :=
      ⟨(e.symm g.vertex, g.face), by simpa only [reindex_edge, Equiv.apply_symm_apply] using g.property⟩
    let back : Germ (LiftIncidence v A) s.edge := ⟨(e h.vertex, h.face), h.property⟩
    have same : back = g := Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)
    have other : ((s.reindex e).other h).vertex = e.symm (s.other g).vertex := by
      change e.symm (s.other back).vertex = _
      rw [same]
    change sign h.vertex i = _
    rw [← other]
    have here : e h.vertex = g.vertex := e.apply_symm_apply _
    exact orient.across h (by simpa only [reindex_edge, here] using hi)
      (by simpa only [reindex_edge, other, Equiv.apply_symm_apply] using hj)

theorem noncoorientable_reindex_iff {Q : Type} (e : Q ≃ P) :
    (s.reindex e).Noncoorientable ↔ s.Noncoorientable :=
  ⟨fun bad ⟨_, orient⟩ => bad ⟨_, s.coorientation_reindex e orient⟩,
    fun bad ⟨_, orient⟩ => bad ⟨_, s.coorientation_of_reindex e orient⟩⟩

/-- On a connected pattern a transverse sign at one endpoint fixes all
endpoint signs. -/
theorem coorientations_eq_up_to_sign (connected : s.arcGraph.Preconnected)
    {left right : P → V → ℤ} (lc : s.Coorientation left) (rc : s.Coorientation right)
    {root : P} {i : V} (hi : i ∈ (s.edge root).base.val) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ p j, j ∈ (s.edge p).base.val →
      right p j = ε * left p j := by
  have chooseSign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ right root i = ε * left root i := by
    rcases lc.unit root hi with pl | nl <;> rcases rc.unit root hi with pr | nr
    · exact ⟨1, Or.inl rfl, by simp [pl, pr]⟩
    · exact ⟨-1, Or.inr rfl, by simp [pl, nr]⟩
    · exact ⟨-1, Or.inr rfl, by simp [nl, pr]⟩
    · exact ⟨1, Or.inl rfl, by simp [nl, nr]⟩
  obtain ⟨ε, unit, agree⟩ := chooseSign
  have edge {p : P} {u : V} (hu : u ∈ (s.edge p).base.val)
      (eq : right p u = ε * left p u) : ∀ w, w ∈ (s.edge p).base.val →
        right p w = ε * left p w := by
    intro w hw
    by_cases h : u = w
    · exact h ▸ eq
    · rw [rc.reverse p hu hw h, lc.reverse p hu hw h, eq, mul_neg]
  refine ⟨ε, unit, fun p => s.propagate_on_component
    (T := fun q => ∀ j, j ∈ (s.edge q).base.val → right q j = ε * left q j)
    (connected root p) (edge hi agree) ?_⟩
  intro g agrees
  let c := arcCorners g
  have first : c.corner ∈ (s.edge g.vertex).base.val := by rw [c.firstEdge]; simp
  have last : c.corner ∈ (s.edge (s.other g).vertex).base.val := by rw [c.lastEdge]; simp
  apply edge last
  rw [← rc.across g first last, ← lc.across g first last]
  exact agrees _ first

/-- If a connected cooriented pattern maps to another pattern, its
projection cannot identify two opposite signs at the same endpoint
whenever transverse orientations pull back. -/
theorem noncoorientable_of_opposite_lifts {B Q : Type} [MulAction Gᵐᵒᵖ B]
    {t : NormalType (LiftIncidence v B) Q} (f : P → Q)
    (pullback : ∀ sign, t.Coorientation sign → s.Coorientation (fun p => sign (f p)))
    (connected : s.arcGraph.Preconnected) {sign : P → V → ℤ} (orient : s.Coorientation sign)
    {p q : P} {i : V} (hp : i ∈ (s.edge p).base.val) (hq : i ∈ (s.edge q).base.val)
    (same : f p = f q) (opposite : sign q i = -sign p i) : t.Noncoorientable := by
  intro ⟨target, targetOrient⟩
  obtain ⟨ε,hε,all⟩ := s.coorientations_eq_up_to_sign connected orient (pullback target targetOrient) hp
  have h := (all p i hp).symm.trans ((congrArg (fun r => target r i) same).trans (all q i hq))
  rw [opposite, mul_neg] at h
  rcases hε with hε | hε <;> rcases orient.unit p hp with hs | hs <;> norm_num [hε, hs] at h

/-- Transverse orientations on a component and on its complement combine
into a transverse orientation of the original pattern. -/
theorem coorientation_of_component_and_complement {root : P}
    {on : s.ArcComponent root → V → ℤ}
    {off : {p : P | ¬ s.arcGraph.Reachable root p} → V → ℤ}
    (onOrient : (s.selectComponent root).Coorientation on) (offOrient : (s.eraseComponent root).Coorientation off) :
    ∃ sign, s.Coorientation sign := by
  classical
  let globalSign (p : P) (i : V) : ℤ :=
    if reach : s.arcGraph.Reachable root p then on ⟨p,reach⟩ i else off ⟨p,reach⟩ i
  refine ⟨globalSign, ⟨?_, ?_, ?_⟩⟩
  · intro p i hi
    by_cases h : s.arcGraph.Reachable root p
    · simpa only [globalSign, dite_eq_left h] using onOrient.unit ⟨p,h⟩ hi
    · simpa only [globalSign, dite_eq_right h] using offOrient.unit ⟨p,h⟩ hi
  · intro p i j hi hj different
    by_cases h : s.arcGraph.Reachable root p
    · simpa only [globalSign, dite_eq_left h] using onOrient.reverse ⟨p,h⟩ hi hj different
    · simpa only [globalSign, dite_eq_right h] using offOrient.reverse ⟨p,h⟩ hi hj different
  · intro g i hi hj
    have step := (s.adj_other g).reachable
    by_cases h : s.arcGraph.Reachable root g.vertex
    · let g' : Germ (LiftIncidence v A) (s.selectComponent root).edge :=
        ⟨(⟨g.vertex,h⟩,g.face),g.property⟩
      simp only [globalSign, dite_eq_left h, dite_eq_left (h.trans step)]
      exact onOrient.across g' hi hj
    · have next : ¬ s.arcGraph.Reachable root (s.other g).vertex := fun r => h (r.trans step.symm)
      let g' : Germ (LiftIncidence v A) (s.eraseComponent root).edge :=
        ⟨(⟨g.vertex,h⟩,g.face),g.property⟩
      simp only [globalSign, dite_eq_right h, dite_eq_right next]
      exact offOrient.across g' hi hj

/-- The component supported at one corner has the transverse direction
pointing away from that corner. Its deletion preserves noncoorientability. -/
theorem noncoorientable_eraseComponent_of_vertex (bad : s.Noncoorientable)
    {root : P} {x : V × A} (supported : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex x) :
    (s.eraseComponent root).Noncoorientable := by
  intro ⟨_, orient⟩
  apply bad
  let sign (_ : s.ArcComponent root) (i : V) : ℤ := if i = x.1 then 1 else -1
  apply s.coorientation_of_component_and_complement (on := sign) _ orient
  refine ⟨?_,?_,fun _ _ _ _ => rfl⟩
  · intro p i hi
    by_cases hix : i = x.1 <;> simp [sign, hix]
  · intro p i j hi hj different
    have eq : (s.edge p.val).base.val = {i,j} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
      · rw [Finset.card_pair different, (s.edge p.val).base.property.2]
    have hx := (supported p.val p.property).member
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · simp [sign, hx, different.symm]
    · simp [sign, hx, different]

theorem preconnected_of_minimal_noncoorientable_weight {n : ℕ}
    {s : NormalType (LiftIncidence v A) (Fin n)} (bad : s.Noncoorientable)
    (least : ∀ (m : ℕ) (t : NormalType (LiftIncidence v A) (Fin m)), t.Noncoorientable → n ≤ m) :
    s.arcGraph.Preconnected := by
  classical
  intro p q
  by_contra away
  let orientSmaller {I : Type} [Fintype I] (t : NormalType (LiftIncidence v A) I) (small : Fintype.card I < n) :
      ∃ sign, t.Coorientation sign := by
    by_contra wrong
    let e := (Fintype.equivFin I).symm
    exact (not_lt_of_ge (least _ _ ((t.noncoorientable_reindex_iff e).mpr wrong))) small
  let _ : Fintype (s.ArcComponent p) := Fintype.ofFinite _
  let _ : Fintype {r : Fin n | ¬ s.arcGraph.Reachable p r} := Fintype.ofFinite _
  have leftSmall : Fintype.card (s.ArcComponent p) < n := by
    have less : Fintype.card (s.ArcComponent p) < Fintype.card (Fin n) := by
      apply Fintype.card_lt_of_injective_not_surjective (fun r : s.ArcComponent p => r.val) Subtype.val_injective
      intro onto
      obtain ⟨r,hr⟩ := onto q
      exact away (hr ▸ r.property)
    simpa only [Fintype.card_fin] using less
  have rightSmall : Fintype.card {r : Fin n | ¬ s.arcGraph.Reachable p r} < n := by
    simpa only [Fintype.card_fin] using s.eraseComponent_card_lt p
  obtain ⟨_,left⟩ := orientSmaller (s.selectComponent p) leftSmall
  obtain ⟨_,right⟩ := orientSmaller (s.eraseComponent p) rightSmall
  exact bad (s.coorientation_of_component_and_complement left right)

end NormalType

/-- Least weight and, at that weight, least hyperbolic length are attained
among finite noncoorientable normal patterns when the class is nonempty. -/
theorem exists_noncoorientable_hyperbolic_minimizer [Fintype V]
    (witness : ∃ (n : ℕ) (s : NormalType (LiftIncidence v A) (Fin n)), s.Noncoorientable) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v A) (Fin n)) (p : Positions n),
      s.Noncoorientable ∧
      (∀ (m : ℕ) (r : NormalType (LiftIncidence v A) (Fin m)), r.Noncoorientable → n ≤ m) ∧
      ∀ (r : NormalType (LiftIncidence v A) (Fin n)) q, r.Noncoorientable →
        hyperbolicLength K n ((LiftedCell.incidenceCover v A).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v A).project r) q := by
  apply exists_hyperbolic_minimizer_of_erasable_vertex_components v A _ witness
  intro n s bad root x supported m numbering
  exact ((s.eraseComponent root).noncoorientable_reindex_iff numbering).mpr
    (s.noncoorientable_eraseComponent_of_vertex bad supported)

end WellNestedWordProblem.Geometry.NormalPattern

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.noncoorientable_reindex_iff
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.coorientations_eq_up_to_sign
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.noncoorientable_of_opposite_lifts
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.noncoorientable_eraseComponent_of_vertex
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.preconnected_of_minimal_noncoorientable_weight
#print axioms WellNestedWordProblem.Geometry.NormalPattern.exists_noncoorientable_hyperbolic_minimizer
