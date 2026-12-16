import WellNestedWordProblem.CubicalGeometry.BooleanMatchingCuts
import WellNestedWordProblem.CubicalGeometry.FilledEmbeddedLinks
import WellNestedWordProblem.CubicalGeometry.DualCellConnectivity

/-! An original cell embeds in the filled graph as the range of
a finite Boolean chart. This uses the actual cell whose
stabilizer is being tested for finite detection. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths
open scoped Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

variable (loops : CubicalOrbitLoops seeds disc K)

theorem filled_cell_boolean_vertices (embed : CellsEmbedded seeds K)
    (c : Finset (Orientation seeds)) (good : Good c) :
    ∃ (I : Type) (_ : Fintype I) (dec : DecidableEq I)
      (chart : (I→Bool)→FilledOrbitVertex disc K),Function.Injective chart ∧
      (∀ x i,(filledOrbitGraph disc K loops).Adj (chart x) (chart (@flipCoordinate I dec i x))) ∧
      (∀ v,v∈Set.range chart ↔ ∃ a : Vertices seeds,a.val∈c ∧ filledVertex disc K a=v) := by
  classical
  obtain ⟨o,origin,F,valid,realizes,patterns⟩ := good.1
  let I := {t : Set G // t∈F}
  let select (x : I→Bool) := (F.attach.filter fun i=>x i=true).image Subtype.val
  have chosen (x : I→Bool) : select x⊆F := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact i.property
  have selection (x : I→Bool) (i : I) : i.val∈select x ↔ x i=true := by
    constructor
    · intro h
      obtain ⟨j,hj,val⟩ := Finset.mem_image.mp h
      exact (Subtype.ext val) ▸ (Finset.mem_filter.mp hj).2
    · intro h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h⟩,rfl⟩
  let exists_ (x : I→Bool) := realizes (select x) (chosen x)
  let vertex (x : I→Bool) : Vertices seeds :=
    ⟨(exists_ x).choose,good.2 _ (exists_ x).choose_spec.1⟩
  let chart (x : I→Bool) := filledVertex disc K (vertex x)
  have atCell (x : I→Bool) : (vertex x).val∈c := (exists_ x).choose_spec.1
  have read (x : I→Bool) (s : Set G) : s∈(vertex x).val.chosen ↔ flipChoice o (select x) s :=
    (exists_ x).choose_spec.2 s
  have original_inj : Function.Injective vertex := by
    intro x y eq
    have original : (vertex x).val=(vertex y).val := congrArg Subtype.val eq
    have same : (select x:Set (Set G))=select y := by
      rw [←difference_of_flip_pattern (fun u h=>valid u (chosen x h)) (read x),
        ←difference_of_flip_pattern (fun u h=>valid u (chosen y h)) (read y),original]
    funext i
    have position : i.val∈select x ↔ i.val∈select y :=
      Set.ext_iff.mp same i.val
    have bits := (selection x i).symm.trans (position.trans (selection y i))
    cases hx : x i <;> cases hy : y i <;> simp_all
  have add (x : I→Bool) (i : I) (none : x i=false) :
      select (flipCoordinate i x)=insert i.val (select x) := by
    ext u
    by_cases h : u∈F
    · let j : I := ⟨u,h⟩
      change j.val∈select (flipCoordinate i x) ↔ j.val∈insert i.val (select x)
      rw [selection,Finset.mem_insert,selection]
      by_cases same : j=i
      · rw [same]
        simp [flipCoordinate,none]
      · have different : j.val≠i.val := fun eq=>same (Subtype.ext eq)
        simp [flipCoordinate,Function.update_of_ne same,different]
    · have ne : u≠i.val := fun eq=>h (eq.symm ▸ i.property)
      have none₁ : u∉select (flipCoordinate i x) := fun yes=>h (chosen _ yes)
      have none₂ : u∉select x := fun yes=>h (chosen _ yes)
      simp [none₁,none₂,ne]
  refine ⟨I,inferInstance,inferInstance,chart,?_,?_,?_⟩
  · intro x y same
    let u : c := ⟨(vertex x).val,atCell x⟩
    let v : c := ⟨(vertex y).val,atCell y⟩
    have eq : u=v := filled_cube_vertex_injective disc K embed good (show
      filledCubeVertex disc K good u=filledCubeVertex disc K good v from same)
    exact original_inj (Subtype.ext (congrArg (fun z : c=>z.val) eq))
  · have go (x : I→Bool) (i : I) (none : x i=false) :
        (filledOrbitGraph disc K loops).Adj (chart x) (chart (flipCoordinate i x)) := by
      have no : i.val∉select x := fun yes=>Bool.false_ne_true (none.symm.trans ((selection x i).mp yes))
      have next := adjacent_insert_flip o (vertex x).val (vertex (flipCoordinate i x)).val
        (select x) i.val (valid _ i.property) no (read x) (fun u=>(read _ u).trans (by rw [add x i none]))
      exact ⟨vertex x,vertex (flipCoordinate i x),next,rfl,rfl⟩
    intro x i
    cases h : x i
    · exact go x i h
    · have none : flipCoordinate i x i=false := by simp [flipCoordinate,h]
      have moved := go (flipCoordinate i x) i none
      rw [flip_coordinate_involutive] at moved
      exact moved.symm
  · intro v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨vertex x,atCell x,rfl⟩
    · rintro ⟨a,inside,rfl⟩
      obtain ⟨S,subset,atA⟩ := patterns a.val inside
      let x (i : I) : Bool := decide (i.val∈S)
      have same : select x=S := by
        ext u
        by_cases h : u∈F
        · let i : I := ⟨u,h⟩
          change i.val∈select x ↔ i.val∈S
          rw [selection]
          simp [x]
        · have notS : u∉S := fun yes=>h (subset yes)
          have notX : u∉select x := fun yes=>h (chosen x yes)
          simp [notS,notX]
      have eq : (vertex x).val=a.val := by
        apply Orientation.ext_chosen
        ext u
        exact (read x u).trans ((same ▸ atA u).symm)
      exact ⟨x,congrArg (filledVertex disc K) (Subtype.ext eq)⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_cell_boolean_vertices
