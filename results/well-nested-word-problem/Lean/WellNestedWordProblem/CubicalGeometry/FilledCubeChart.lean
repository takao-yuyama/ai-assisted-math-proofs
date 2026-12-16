import WellNestedWordProblem.CubicalGeometry.FilledSquareUniqueness
import WellNestedWordProblem.CubicalGeometry.VertexLink
import WellNestedWordProblem.CubicalGeometry.DualCellConnectivity

/-! Every finite clique of orbit directions has a Boolean
chart. Its labelled faces are actual projected squares,
with the chosen directions on its initial edges. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

structure FilledCubeChart {I : Type} [DecidableEq I] (direction : I→FilledOrbitGerm disc K) where
  vertex : Finset I→FilledOrbitVertex disc K
  injective : Function.Injective vertex
  edge : ∀ (J : Finset I) (i : I),i∉J → FilledOrbitGerm disc K
  source : ∀ J i h,filledGermSource disc K (edge J i h)=vertex J
  target : ∀ J i h,filledGermTarget disc K (edge J i h)=vertex (insert i J)
  atOrigin : ∀ i,edge ∅ i (Finset.notMem_empty _) =direction i
  face : ∀ J i j (hi : i∉J) (hj : j∉J) (ne : i≠j),
    FilledSquare disc K (edge J i hi)
      (edge (insert i J) j (fun h=>(Finset.mem_insert.mp h).elim (fun e=>ne e.symm) hj))
      (edge J j hj)
      (edge (insert j J) i (fun h=>(Finset.mem_insert.mp h).elim ne hi))

theorem filled_boolean_chart_of_lifted_directions (embed : CellsEmbedded seeds K)
    (A : Finset (FilledOrbitGerm disc K)) (e : Germ seeds) (f : A→Germ seeds)
    (proj : ∀ i : A,filledGerm disc K (f i)=i.val)
    (base : ∀ i : A,(f i).base=e.base)
    (adj : ∀ i j : A,i≠j → (germGraph seeds).Adj (f i) (f j)) :
    ∃ C : FilledCubeChart disc K (fun i : A=>i.val),C.vertex ∅=filledVertex disc K e.base := by
  let meaning (i : A) : Direction e.base := ⟨(f i).tip,base i ▸ (f i).edge⟩
  have proper : Function.Injective meaning := by
    intro i j equal
    have same : f i=f j := Germ.ext' ((base i).trans (base j).symm) (congrArg Subtype.val equal)
    exact Subtype.ext ((proj i).symm.trans (same ▸ (proj j)))
  let D := A.attach.image meaning
  have inD (i : A) : meaning i∈D := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have link (x) (hx : x∈D) (y) (hy : y∈D) (ne : x≠y) : (linkGraph e.base).Adj x y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,_,w,away,fst,snd⟩ := adj i j (fun h=>ne (congrArg meaning h))
    exact ⟨ne,w,base i ▸ away,fst,snd⟩
  obtain ⟨c,cube,root,_,_,realize,_⟩ := clique_cube_full_chart e.base D link
  let good := dual_cube_good_of_reachable_corner cube root
  let sideAt (i : A) := side (meaning i)
  have sideAt_inj : Function.Injective sideAt := side_inj.comp proper
  let walls (J : Finset A) := J.image sideAt
  have allowed (J : Finset A) : walls J⊆D.image side := by
    intro U h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (inD i)
  have exists_ (J : Finset A) := realize (walls J) (allowed J)
  let face (J : Finset A) : c := ⟨(exists_ J).choose,(exists_ J).choose_spec.1⟩
  let original (J : Finset A) : Vertices seeds := ⟨(face J).val,good.2 _ (face J).property⟩
  have pattern (J : Finset A) (U : Set G) : U∈(original J).val.chosen ↔ flipChoice e.base.val (walls J) U :=
    (exists_ J).choose_spec.2 U
  have starts (J : Finset A) (U : Set G) (mem : U∈walls J) : U∈e.base.val.chosen := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact (side_at (meaning i)).1
  have face_inj : Function.Injective face := by
    intro J T eq
    have left := difference_of_flip_pattern (starts J) (pattern J)
    have right := difference_of_flip_pattern (starts T) (pattern T)
    have eqOriginal : (original J).val=(original T).val := congrArg (fun v : c=>v.val) eq
    have eqWalls : (walls J : Set (Set G))=(walls T : Set (Set G)) := by
      rw [←left,←right,eqOriginal]
    ext i
    have read (Q : Finset A) : sideAt i∈(walls Q : Set (Set G)) ↔ i∈Q := by
      constructor
      · intro h
        obtain ⟨j,mem,eqSide⟩ := Finset.mem_image.mp h
        exact sideAt_inj eqSide ▸ mem
      · exact Finset.mem_image_of_mem _
    rw [←read J,←read T,eqWalls]
  have original_inj : Function.Injective original := by
    intro J T equal
    exact face_inj (Subtype.ext (congrArg (fun v : Vertices seeds=>v.val) equal))
  have bottom : original ∅=e.base := by
    apply Subtype.ext
    apply Orientation.ext_chosen
    ext U
    simpa [walls,flipChoice] using pattern ∅ U
  have single (i : A) : original {i}=(f i).tip := by
    apply Subtype.ext
    apply Orientation.ext_chosen
    ext U
    have one := choices_from_difference _ _ _ (side_diff (meaning i)) U
    have here : U∈(original {i}).val.chosen ↔ flipChoice e.base.val {sideAt i} U := by
      simpa [walls] using pattern {i} U
    exact here.trans one.symm
  have step (J : Finset A) (i : A) (out : i∉J) : (dualGraph seeds).Adj (original J).val (original (insert i J)).val := by
    have fresh : sideAt i∉walls J := by
      intro h
      obtain ⟨j,yes,same⟩ := Finset.mem_image.mp h
      exact out (sideAt_inj same ▸ yes)
    apply adjacent_insert_flip e.base.val (original J).val (original (insert i J)).val (walls J) (sideAt i)
      (side_at (meaning i)).1 fresh (pattern J)
    simpa only [walls,Finset.image_insert] using pattern (insert i J)
  let edge (J : Finset A) (i : A) (out : i∉J) : FilledOrbitGerm disc K :=
    filledGerm disc K ⟨original J,original (insert i J),step J i out⟩
  let outChart : FilledCubeChart disc K (fun i : A=>i.val) := {
    vertex := fun J=>filledCubeVertexEmbedding disc K embed good (face J)
    injective := (filledCubeVertexEmbedding disc K embed good).injective.comp face_inj
    edge := edge
    source := fun _ _ _=>rfl
    target := fun _ _ _=>rfl
    atOrigin := by
      intro i
      have eq : (⟨original ∅,original (insert i ∅),step ∅ i (Finset.notMem_empty _)⟩ : Germ seeds)=f i :=
        Germ.ext' (bottom.trans (base i).symm) (single i)
      exact (congrArg (filledGerm disc K) eq).trans (proj i)
    face := by
      intro J i j hi hj ne
      have omitJ : j∉insert i J := fun h=>(Finset.mem_insert.mp h).elim (fun e=>ne e.symm) hj
      have omitI : i∉insert j J := fun h=>(Finset.mem_insert.mp h).elim ne hi
      let a := original J
      let b := original (insert i J)
      let z := original (insert j J)
      let d := original (insert j (insert i J))
      have merge : insert j (insert i J)=insert i (insert j J) := Finset.insert_comm ..
      have zd : (dualGraph seeds).Adj z.val d.val := by
        change (dualGraph seeds).Adj z.val (original (insert j (insert i J))).val
        rw [merge]
        exact step (insert j J) i omitI
      have bz : b≠z := by
        intro same
        have eq := original_inj same
        exact (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self i J)).elim ne hi
      have away : a≠d := fun same=>hi ((original_inj same).symm ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_self i J))
      have last : (⟨z,original (insert i (insert j J)),step (insert j J) i omitI⟩ : Germ seeds)=
          ⟨z,d,zd⟩ :=
        Germ.ext' rfl (congrArg original merge.symm)
      exact ⟨a,b,z,d,step J i hi,step (insert i J) j omitJ,step J j hj,zd,bz,away,rfl,rfl,rfl,
        congrArg (filledGerm disc K) last⟩ }
  exact ⟨outChart,congrArg (filledVertex disc K) bottom⟩

theorem filled_clique_has_boolean_chart (sep : LinkSeparated seeds disc K 3) (embed : CellsEmbedded seeds K)
    (A : Finset (FilledOrbitGerm disc K)) (e : Germ seeds)
    (anchor : filledGerm disc K e∈A) :
    let _ := germAction disc
    (∀ u∈A,∀ v∈A,u≠v → Edge K (germGraph seeds) u v) →
    ∃ C : FilledCubeChart disc K (fun i : A=>i.val),C.vertex ∅=filledVertex disc K e.base := by
  let _ := germAction disc
  dsimp only
  intro pairwise
  obtain ⟨f,proj,adj⟩ := lift_clique (germGraph seeds)
    (fun (k : K) {x y} edge=>germ_move disc k.val edge) sep A e anchor pairwise
  have base (i : A) : (f i).base=e.base := by
    rcases (proj i).2 with same|close
    · exact congrArg Germ.base same.symm
    · exact close.1.symm
  exact filled_boolean_chart_of_lifted_directions disc K embed A e f (fun i=>(proj i).1) base adj

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_clique_has_boolean_chart
