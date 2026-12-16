import WellNestedWordProblem.RelativeSurfaceMaps.MarkedGeneratorBound
import WellNestedWordProblem.RelativeSurfaceMaps.TerminalRefinement

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {B P : Type} [Fintype B] [DecidableEq B] [Fintype P] {m : ℕ}

/-- A relative refinement may use two kinds of peripheral directions
at the selected vertex, namely actual edge directions and directions
of the fixed family of marks in the ambient group. -/
def CyclicDecomposition.markedStep (mark : P → FreeGroup B) (S T : CyclicDecomposition B m) : Prop :=
  edgeSupport S.act ⊆ edgeSupport T.act ∧
  (∀ H, Elliptic T.act H → Elliptic S.act H) ∧
  ∃ (v : S.V) (_ : S.atlas.side (orbitOf S.act v) = true),
    ¬ Elliptic T.act (Fix S.act v) ∧
    ∃ (J : Type) (_ : Fintype J) (u : J → Fix S.act (S.atlas.domain.point (orbitOf S.act v))),
      (∀ j, u j ≠ 1) ∧
      (let _ := S.decideBasis (orbitOf S.act v)
       ¬ HasFreeSplitting (fun j => (S.basis (orbitOf S.act v) (u j)).toWord)) ∧
      ∀ j, direction (u j : FreeGroup B) ∈ edgeSupport S.act ∨
        ∃ p, direction (u j : FreeGroup B) = direction (mark p)

/-- There is no infinite sequence of relative refinements that
preserves edge directions and loses the stated elliptic vertex groups. -/
theorem no_marked_chain (D : ℕ → CyclicDecomposition B m) (mark : P → FreeGroup B)
    (markLive : ∀ p, mark p ≠ 1) (step : ∀ i, CyclicDecomposition.markedStep mark (D i) (D (i+1))) :
    False := by
  classical
  let E (i : ℕ) := (D i).atlas.support
  let M : Finset (Class (FreeGroup B)) := Finset.univ.image (fun p => direction (mark p))
  have asSet (i : ℕ) : (E i : Set (Class (FreeGroup B))) = edgeSupport (D i).act :=
    (D i).atlas.coe_support free_centralizer (D i).nonisolated
  have grow (i : ℕ) : E i ⊆ E (i+1) := by
    intro q h
    have old : q ∈ (E i : Set (Class (FreeGroup B))) := h
    have later := (step i).1 (asSet i ▸ old)
    change q ∈ (E (i+1) : Set (Class (FreeGroup B)))
    rw [asSet]
    exact later
  have bounded (i : ℕ) : (E i).card ≤ 5 * Nat.card B + m := by
    let S := D i
    let _ := S.atlas.finite_orbits
    let _ := S.finiteBasis
    let _ := S.decideBasis
    have bound := uniform_complexity S.atlas (MulEquiv.refl (FreeGroup B)) S.X S.basis S.nonabelian
      S.markedCenters S.nonisolated S.reduced
    have le : Nat.card S.atlas.Center ≤ Nat.card (Orbit S.act) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_fin] at bound
    exact S.atlas.support_card.trans (by omega)
  obtain ⟨k,stable⟩ := stable_support E (5 * Nat.card B + m) grow bounded
  let L := {l : Class (FreeGroup B) // l ∈ E k ∪ M}
  let _ : Fintype L := Finset.fintypeCoeSort (E k ∪ M)
  have generators (l : L) : ∃ r : FreeGroup B, r ≠ 1 ∧ direction r = l.val ∧
      ∀ y : FreeGroup B, direction y = l.val →
        ∃ (g : FreeGroup B) (n : ℤ), y = (MulAut.conj g) (r^n) := by
    have witness : ∃ x : FreeGroup B, x ≠ 1 ∧ direction x = l.val := by
      rcases Finset.mem_union.mp l.property with inside|extra
      · have mem : l.val ∈ edgeSupport (D k).act := asSet k ▸ inside
        obtain ⟨e,x,hx,_,dir⟩ := mem
        exact ⟨x,hx,dir⟩
      · obtain ⟨p,_,eq⟩ := Finset.mem_image.mp extra
        exact ⟨mark p,markLive p,eq⟩
    obtain ⟨x,hx,dir⟩ := witness
    obtain ⟨r,hr,gen⟩ := generator_and_powers free_centralizer x hx
    obtain ⟨g,n,eq⟩ := gen x rfl
    have live : r^n ≠ 1 := fun h => hx (by simpa only [h,map_one] using eq)
    have direction_eq : direction x = direction r :=
      (congrArg direction eq).trans ((conjugate_direction g _).trans
        (same_direction free_centralizer live hr ((Commute.refl _).zpow_left _)))
    exact ⟨r,hr,direction_eq.symm.trans dir,fun y eq => gen y (eq.trans dir.symm)⟩
  choose r rLive rDirection powers using generators
  apply no_bounded_chain (Atlas.uniformBall r) (fun j => (D (k+j)).V)
    (fun j => (D (k+j)).tree) (fun j => (D (k+j)).act) (fun j => (step (k+j)).2.1)
  intro j
  let i := k+j
  let S := D i
  obtain ⟨v,old,gone,J,finite,u,live,irr,marked⟩ := (step i).2.2
  let _ := finite
  let _ := S.finiteBasis
  let _ := S.decideBasis
  let q := orbitOf S.act v
  let H := Fix S.act (S.atlas.domain.point q)
  let _ := many_basis (S.basis q) (S.nonabelian ⟨q,old⟩)
  have support (p : J) : ∃ l : L, direction (u p : FreeGroup B) = direction (r l) := by
    have inside : direction (u p : FreeGroup B) ∈ E k ∪ M := by
      rcases marked p with edge|other
      · apply Finset.mem_union_left
        have mem : direction (u p : FreeGroup B) ∈ (E i : Set (Class (FreeGroup B))) :=
          (asSet i).symm ▸ edge
        exact stable j ▸ mem
      · obtain ⟨p',eq⟩ := other
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p',Finset.mem_univ _,eq.symm⟩)
    let l : L := ⟨_,inside⟩
    exact ⟨l,(rDirection l).symm⟩
  have pow (l : L) (x : FreeGroup B) (dir : direction x = direction (r l)) :
      ∃ g : FreeGroup B, ∃ n : ℤ, x = (MulAut.conj g) ((r l)^n) :=
    powers l x (dir.trans (rDirection l))
  obtain ⟨g,F,small,spans⟩ := CoreGraph.bounded_generators_with_markers H (S.basis q)
    (S.nonabelian ⟨q,old⟩) u live r rLive pow support irr
  have sub : F ⊆ Atlas.uniformBall r := by
    intro h hx
    apply (BoundaryCut.norm_ball _).mem_toFinset.mpr
    exact (Nat.le_of_lt (small h hx)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 4 (S.atlas.local_rank S.X S.basis S.nonabelian q)))
  let d := S.atlas.domain
  let k' := coord d v
  have hits : S.act.act k' (d.point q) = v := locates d v
  refine ⟨v,gone,k'*g,F,sub,?_⟩
  rw [←hits,Atlas.translate_fix]
  change H.map (MulAut.conj k').toMonoidHom = _
  rw [←spans,Subgroup.map_map,map_mul]
  rfl

theorem exists_terminal_with_markers (start : CyclicDecomposition B m) (mark : P → FreeGroup B)
    (markLive : ∀ p, mark p ≠ 1) (step : CyclicDecomposition B m → CyclicDecomposition B m → Prop)
    (valid : ∀ ⦃S T⦄, step S T → CyclicDecomposition.markedStep mark S T) :
    ∃ last, Relation.ReflTransGen step start last ∧ ¬ ∃ next, step last next :=
  exists_terminal_of_no_sequence start step (fun seq h => no_marked_chain seq mark markLive (fun i => valid (h i)))

#print axioms no_marked_chain
#print axioms exists_terminal_with_markers
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement
