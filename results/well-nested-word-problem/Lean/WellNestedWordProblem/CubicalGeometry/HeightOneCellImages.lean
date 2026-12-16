import WellNestedWordProblem.CubicalGeometry.HeightOneCells
import WellNestedWordProblem.CubicalGeometry.FilledHeight

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth Classical
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

private theorem card_transport (x:G) (c:Finset (Orientation seeds)) :
    (c.image (translateChoice x)).card=c.card := Finset.card_image_of_injective _ (fun a b eq=>by
  simpa [translateChoice_mul] using congrArg (translateChoice x⁻¹) eq)

/-- One ordinary ball controls all original positive-dimensional
cell stabilizers up to conjugacy; any quotient embedding this ball
is injective on each of these stabilizers. -/
theorem height_one_injective_cells (m:Marking ev) (L:LocalFamily seeds) (F:Family (fun r:L.cells=>pointGroup r.val))
    (one:F.depth=1) : ∃R:Nat,∀{Q:Type} [Group Q] (π:G→*Q),Set.InjOn π {g | m.norm.len g≤R} →
      ∀c:Finset (Orientation seeds),Good c → 1<c.card → Set.InjOn π (stabilizer c:Set G) := by
  classical
  have bound (r:L.cells) : ∃n:Nat,1<r.val.card → ∀g∈stabilizer r.val,m.norm.len g≤n := by
    by_cases pos:1<r.val.card
    · let _:=height_one_positive_cells L F one r.val (L.good r.val r.property) pos
      let _:=Fintype.ofFinite (stabilizer r.val)
      let size (a:stabilizer r.val):=m.norm.len a.val
      exact ⟨Finset.univ.sup size,fun _ g hg=>Finset.le_sup (f:=size) (Finset.mem_univ (⟨g,hg⟩:stabilizer r.val))⟩
    · exact ⟨0,fun h=>(pos h).elim⟩
  choose n good using bound
  let R:=Finset.univ.sup n
  refine ⟨R,fun π inj c hc pos a ha b hb eq=>?_⟩
  obtain ⟨x,rep⟩:=L.cover c hc
  let r:L.cells:=⟨_,rep⟩
  have rp:1<r.val.card:=by change 1<(c.image _).card; rwa [card_transport]
  have limit (z:G) (hz:z∈stabilizer c):m.norm.len (x*z*x⁻¹)≤R :=
    (good r rp _ (translate_stabilizer x hz)).trans (Finset.le_sup (f:=n) (Finset.mem_univ r))
  have same:x*a*x⁻¹=x*b*x⁻¹:=inj (limit a ha) (limit b hb) (by simp [map_mul,map_inv,eq])
  exact (MulAut.conj x).injective same

/-- The images in the filled group of all original cell stabilizers
are finite in height one, for cells in every translate of an orbit
representative. -/
theorem height_one_cell_images (L:LocalFamily seeds) (F:Family (fun r:L.cells=>pointGroup r.val))
    (one:F.depth=1) {K:∀r:L.cells,Subgroup (pointGroup r.val)} {bad:∀c:F.configs,Finset (setwise G c.val)}
    (f:Filling F K bad) (c:Finset (Orientation seeds)) (hc:Good c) :
    Finite ((stabilizer c).map (QuotientGroup.mk' f.kernel)) := by
  classical
  let π:=QuotientGroup.mk' f.kernel
  obtain ⟨x,rep⟩:=L.cover c hc
  let r:L.cells:=⟨_,rep⟩
  have known:Finite ((stabilizer r.val).map π):=by
    cases finite_or_infinite (pointGroup r.val) with
    | inl fin =>
      let D:=(pointGroup r.val).subgroupOf (stabilizer r.val)
      have fd:Finite D:=Finite.of_injective (fun a:D=>(⟨a.val.val,a.property⟩:pointGroup r.val))
        (fun a b eq=>Subtype.ext (Subtype.ext (congrArg (fun p:pointGroup r.val=>p.val) eq)))
      have _ := (Subgroup.finite_iff_finite_and_finiteIndex D).mpr ⟨fd,point_index _⟩
      exact Finite.of_surjective (π.subgroupMap _) (π.subgroupMap_surjective _)
    | inr inf =>
      rw [height_one_stabilizer L F one r]
      exact f.height_one one r
  let emb (z:(stabilizer c).map π):(stabilizer r.val).map π:=⟨MulAut.conj (π x) z.val,by
    obtain ⟨a,ha,eq⟩:=z.property
    exact ⟨_,translate_stabilizer x ha,by simp [MulAut.conj_apply,map_mul,←eq]⟩⟩
  exact Finite.of_injective emb (fun a b eq=>Subtype.ext ((MulAut.conj (π x)).injective (congrArg Subtype.val eq)))

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.height_one_injective_cells
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.height_one_cell_images
