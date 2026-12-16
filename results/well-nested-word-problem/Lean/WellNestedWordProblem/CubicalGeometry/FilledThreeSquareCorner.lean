import WellNestedWordProblem.CubicalGeometry.FilledChartsFromFlag

/-! Three pairwise square corners complete to a single cube.
The new faces share consistent directed edges to the opposite
vertex. This is the local completion used for a new graph ball. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

theorem filled_square_initial_directions_touch {a b a' b' : FilledOrbitGerm disc K}
    (square : FilledSquare disc K a b' b a') :
    let _ := germAction disc
    Edge K (germGraph seeds) a b := by
  let _ := germAction disc
  obtain ⟨x,y,z,w,xy,yw,xz,zw,near,apart,rfl,rfl,rfl,rfl⟩ := square
  exact ⟨⟨x,y,xy⟩,⟨x,z,xz⟩,rfl,rfl,rfl,near,w,apart,yw,zw⟩

/-- The two local inputs used by the ball construction are
unique square completions and Boolean charts for flag cliques. -/
structure FilledSquareGeometry : Prop where
  unique : ∀ {e f g h f' h' : FilledOrbitGerm disc K},
    FilledSquare disc K e f g h → FilledSquare disc K e f' g h' → f=f' ∧ h=h'
  chart : ∀ (A : Finset (FilledOrbitGerm disc K)) (raw : Germ seeds),filledGerm disc K raw∈A →
    let _ := germAction disc
    (∀ u∈A,∀ v∈A,u≠v → Edge K (germGraph seeds) u v) →
    ∃ C : FilledCubeChart disc K (fun i : A=>i.val),C.vertex ∅=filledVertex disc K raw.base

theorem filledSquareGeometryOfLinkSeparation (embed : CellsEmbedded seeds K) (sep : LinkSeparated seeds disc K 3) :
    FilledSquareGeometry disc K where
  unique := filled_square_determined_by_corner disc K sep
  chart := filled_clique_has_boolean_chart disc K sep embed

theorem filledSquareGeometryOfFlag (embed : CellsEmbedded seeds K) (flag : OrbitLinkFlag seeds disc K)
    (unique : (germSystem disc).UniqueClique K 2) : FilledSquareGeometry disc K where
  unique := filled_square_determined_by_aligned_corner disc K (orbit_corner_alignment_of_unique_cliques disc K unique)
  chart := filled_clique_has_boolean_chart_of_flag disc K flag embed

theorem filled_three_square_corners_complete_of_geometry (geometry : FilledSquareGeometry disc K)
    (embed : CellsEmbedded seeds K)
    {a b c bA aB cA aC cB bC : FilledOrbitGerm disc K}
    (ab : FilledSquare disc K a bA b aB) (ac : FilledSquare disc K a cA c aC)
    (bc : FilledSquare disc K b cB c bC) :
    ∃ abT acT bcT,
      FilledSquare disc K bA abT cA acT ∧
      FilledSquare disc K aB abT cB bcT ∧
      FilledSquare disc K aC acT bC bcT := by
  let _ := germAction disc
  obtain ⟨raw,rfl⟩ := Quotient.mk_surjective a
  let a := filledGerm disc K raw
  have neAB : a≠b := fun h=>(filled_square_distinct_diagonals disc K embed ab).1
    (congrArg (filledGermTarget disc K) h)
  have neAC : a≠c := fun h=>(filled_square_distinct_diagonals disc K embed ac).1
    (congrArg (filledGermTarget disc K) h)
  have neBC : b≠c := fun h=>(filled_square_distinct_diagonals disc K embed bc).1
    (congrArg (filledGermTarget disc K) h)
  let F : Finset (FilledOrbitGerm disc K) := {a,b,c}
  have a_mem : a∈F := by simp [F]
  have b_mem : b∈F := by simp [F]
  have c_mem : c∈F := by simp [F]
  have eAB := filled_square_initial_directions_touch disc K ab
  have eAC := filled_square_initial_directions_touch disc K ac
  have eBC := filled_square_initial_directions_touch disc K bc
  have reverse {u v : FilledOrbitGerm disc K} (h : Edge K (germGraph seeds) u v) :
      Edge K (germGraph seeds) v u := by
    obtain ⟨s,t,hs,ht,st⟩ := h
    exact ⟨t,s,ht,hs,st.symm⟩
  have clique (u) (hu : u∈F) (v) (hv : v∈F) (ne : u≠v) : Edge K (germGraph seeds) u v := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact eAB
    · exact eAC
    · exact reverse eAB
    · exact (ne rfl).elim
    · exact eBC
    · exact reverse eAC
    · exact reverse eBC
    · exact (ne rfl).elim
  obtain ⟨C,_⟩ := geometry.chart F raw a_mem clique
  let i : F := ⟨a,a_mem⟩
  let j : F := ⟨b,b_mem⟩
  let k : F := ⟨c,c_mem⟩
  have ij : i≠j := fun e=>neAB (congrArg Subtype.val e)
  have ik : i≠k := fun e=>neAC (congrArg Subtype.val e)
  have jk : j≠k := fun e=>neBC (congrArg Subtype.val e)
  have init (t : F) : C.edge ∅ t (Finset.notMem_empty _) = t.val := C.atOrigin t
  have firstAB := C.face ∅ i j (Finset.notMem_empty _) (Finset.notMem_empty _) ij
  have firstAC := C.face ∅ i k (Finset.notMem_empty _) (Finset.notMem_empty _) ik
  have firstBC := C.face ∅ j k (Finset.notMem_empty _) (Finset.notMem_empty _) jk
  rw [init i,init j] at firstAB
  rw [init i,init k] at firstAC
  rw [init j,init k] at firstBC
  obtain ⟨eqAB,eqBA⟩ := geometry.unique firstAB ab
  obtain ⟨eqAC,eqCA⟩ := geometry.unique firstAC ac
  obtain ⟨eqBC,eqCB⟩ := geometry.unique firstBC bc
  have i_j : i∉({j} : Finset F) := fun e=>ij (Finset.mem_singleton.mp e)
  have j_i : j∉({i} : Finset F) := fun e=>ij (Finset.mem_singleton.mp e).symm
  have i_k : i∉({k} : Finset F) := fun e=>ik (Finset.mem_singleton.mp e)
  have k_i : k∉({i} : Finset F) := fun e=>ik (Finset.mem_singleton.mp e).symm
  have j_k : j∉({k} : Finset F) := fun e=>jk (Finset.mem_singleton.mp e)
  have k_j : k∉({j} : Finset F) := fun e=>jk (Finset.mem_singleton.mp e).symm
  have lastA := C.face {i} j k j_i k_i jk
  have lastB := C.face {j} i k i_j k_j ik
  have lastC := C.face {k} i j i_k j_k ij
  have C_bA : C.edge {i} j j_i=bA := eqAB
  have C_aB : C.edge {j} i i_j=aB := eqBA
  have C_cA : C.edge {i} k k_i=cA := eqAC
  have C_aC : C.edge {k} i i_k=aC := eqCA
  have C_cB : C.edge {j} k k_j=cB := eqBC
  have C_bC : C.edge {k} j j_k=bC := eqCB
  rw [C_bA,C_cA] at lastA
  rw [C_aB,C_cB] at lastB
  rw [C_aC,C_bC] at lastC
  have pairsAB : insert i ({j} : Finset F)=insert j {i} := Finset.pair_comm ..
  have pairsAC : insert i ({k} : Finset F)=insert k {i} := Finset.pair_comm ..
  have pairsBC : insert j ({k} : Finset F)=insert k {j} := Finset.pair_comm ..
  refine ⟨C.edge (insert j {i}) k (fun h=>(Finset.mem_insert.mp h).elim (fun eq=>jk eq.symm) k_i),
    C.edge (insert k {i}) j (fun h=>(Finset.mem_insert.mp h).elim jk j_i),
    C.edge (insert k {j}) i (fun h=>(Finset.mem_insert.mp h).elim ik i_j),lastA,?_,?_⟩
  · simpa only [pairsAB] using lastB
  · simpa only [pairsAC,pairsBC] using lastC

theorem filled_three_square_corners_complete (sep : LinkSeparated seeds disc K 3)
    (embed : CellsEmbedded seeds K)
    {a b c bA aB cA aC cB bC : FilledOrbitGerm disc K}
    (ab : FilledSquare disc K a bA b aB) (ac : FilledSquare disc K a cA c aC)
    (bc : FilledSquare disc K b cB c bC) :
    ∃ abT acT bcT,
      FilledSquare disc K bA abT cA acT ∧
      FilledSquare disc K aB abT cB bcT ∧
      FilledSquare disc K aC acT bC bcT :=
  filled_three_square_corners_complete_of_geometry disc K (filledSquareGeometryOfLinkSeparation disc K embed sep)
    embed ab ac bc

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_three_square_corners_complete
