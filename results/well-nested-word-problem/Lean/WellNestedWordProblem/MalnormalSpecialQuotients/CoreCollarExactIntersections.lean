import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWordGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.ProtectedCollarItineraries

/-! No unexpected boundary elements enter the enlarged group.
If a reduced itinerary joins two points on one boundary,
every long span has to run in that same boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
noncomputable section

variable {G I V : Type} [Group G] [MulAction G V]
variable {H : Subgroup G} {R : I→Subgroup G}
variable {D : Distance V}
variable (B : Set V) (A : I→Set V)
local notation "P" => (fun i=>MulAction.stabilizer G (A i))

theorem enlarged_core_preserves_boundary_transports
    (stays : H≤MulAction.stabilizer G B)
    (boundary : ∀ i,R i≤P i) (contains : ∀ i,H⊓P i≤R i)
    (distinct : ∀ i j (g : H),g.val • A i=A j→i=j)
    (geo : Geodesic D) (iso : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (cvB : Convex D B) (cvA : ∀ i,Convex D (A i)) (meets : ∀ i,(B∩A i).Nonempty)
    (C M : ℕ) (hyp : Rips.FourPoint D C) (wideM : 8*C≤M)
    (far : ∀ i (r : R i),r.val∉H → ∀ x∈B,∀ y∈B,
      2*allowance C 0 M+max M (3*C)<D.d x (r.val • y))
    (overlapSmall : ∀ (g h : G) i j,g • A i≠h • A j→OverlapBound D (g • A i) (h • A j) (4*C) M)
    (overlapLarge : ∀ (g h : G) i j,g • A i≠h • A j→OverlapBound D (g • A i) (h • A j) (8*C) M)
    (i j : I) (g : G) (member : g∈coreCollarJoin H R) (hit : g • A i=A j) :
    i=j ∧ g∈R j := by
  obtain ⟨w,hw,reduced⟩ := reduced_word_for_core_collar_join P contains g member
  obtain ⟨x,xB,xA⟩ := meets j
  obtain ⟨y,yB,yA⟩ := meets i
  have gy : g • y∈A j := hit ▸ Set.smul_mem_smul_set yA
  obtain ⟨c,readCore,readRed,width⟩ := corridor_of_core_collar_word B A w stays boundary distinct
    geo iso cvB cvA meets x C M M far overlapSmall reduced
  have left : x∈c.black 0 := by
    rw [readCore,moved_core_at_start]
    exact xB
  have right : g • y∈c.black w.letters.length := by
    rw [readCore,moved_core_at_end B w stays,hw]
    exact Set.smul_mem_smul_set yB
  have all (k : ℕ) (hk : k<w.letters.length) : movedBoundary A w k hk=A j := by
    by_contra neq
    have test : OverlapBound D (movedBoundary A w k hk) (A j) (8*C) M := by
      unfold movedBoundary at neq ⊢
      have different : w.boundaryMover k hk • A w.letters[k].index ≠ (1 : G) • A j := by
        simpa only [one_smul] using neq
      simpa only [one_smul] using overlapLarge (w.boundaryMover k hk) 1 _ j different
    have test' : OverlapBound D (c.red k) (A j) (0+8*C) M := by
      rw [readRed k hk,zero_add]
      exact test
    have room : 0+8*C<allowance C 0 M := by
      unfold allowance
      omega
    exact protected_collar_excludes_every_distinct_red_span c geo hyp (by omega) (A j)
      (convex_has_zero_tracking (cvA j)) M 0 room width x (g • y) left right
      ⟨x,xA,(D.refl _).le⟩ ⟨g • y,gy,(D.refl _).le⟩ k hk test'
  have atMostOne : w.letters.length≤1 := by
    by_contra! long
    have h0 := all 0 (by omega)
    have h1 := all 1 (by omega)
    exact adjacent_moved_boundaries_distinct A w boundary distinct reduced 0 (by omega)
      (h0.trans h1.symm)
  cases eq : w.letters with
  | nil =>
    have hg : w.last.val=g := by simpa only [value,eq,List.map_nil,List.prod_nil,one_mul] using hw
    have read : w.last.val • A i=A j := hg.symm ▸ hit
    have same := distinct i j w.last read
    have hP : w.last.val∈P j := same ▸ (show w.last.val∈P i from same.symm ▸ read)
    exact ⟨same,hg ▸ contains j ⟨w.last.property,hP⟩⟩
  | cons s tail =>
    have empty : tail=[] := List.length_eq_zero_iff.mp (by
      simp only [eq,List.length_cons] at atMostOne
      omega)
    have length : w.letters=[s] := eq.trans (congrArg (List.cons s) empty)
    have hs : 0<w.letters.length := by simp [length]
    have read : s.core.val • A s.index=A j := by
      have one := all 0 hs
      change (w.prefixValue 0*w.letters[0].core.val) • A w.letters[0].index=A j at one
      simpa only [prefixValue,List.take_zero,List.map_nil,List.prod_nil,one_mul,length,List.getElem_cons_zero] using one
    have label := distinct s.index j s.core read
    have coreIn : s.core.val∈R j := contains j ⟨s.core.property, by
      change s.core.val • A j=A j
      exact (congrArg (fun z=>s.core.val • A z) label.symm).trans read⟩
    have redIn : s.boundary.val∈R j := label ▸ s.boundary.property
    let h := s.core.val*s.boundary.val
    have hR : h∈R j := (R j).mul_mem coreIn redIn
    have value : h*w.last.val=g := by
      simpa only [CoreCollarWord.value,length,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,CoreCollarLetter.value] using hw
    have atA : h • A j=A j := boundary j hR
    have atEnd : w.last.val • A i=A j := by
      apply MulAction.injective h
      change h • (w.last.val • A i)=h • A j
      rw [atA,←mul_smul,value]
      exact hit
    have same := distinct i j w.last atEnd
    have lastIn : w.last.val∈R j := contains j ⟨w.last.property, by
      change w.last.val • A j=A j
      exact (congrArg (fun z=>w.last.val • A z) same.symm).trans atEnd⟩
    exact ⟨same,value ▸ (R j).mul_mem hR lastIn⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord.enlarged_core_preserves_boundary_transports
