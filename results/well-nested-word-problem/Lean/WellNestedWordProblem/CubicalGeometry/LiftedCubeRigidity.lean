import WellNestedWordProblem.CubicalGeometry.BooleanMatchingCuts
import WellNestedWordProblem.CubicalGeometry.SheetComponentOrbits

/-! A gluing step can double every sheet and reverse the new
bit exactly on its fresh seams. If a lifted cube meets those
seams, the bit singles out a full face in the old sheets.
This rules out a cell stabilizer, including an inversion of
a cube with no fixed vertex. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open scoped Pointwise
noncomputable section

variable {Q V X : Type} [Group Q] [MulAction Q X]

def RigidLiftedCubes (site : X→V) (edge : X→X→Prop) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (chart : (I→Bool)→X),
    Function.Injective (site ∘ chart) →
    (∀ v i,edge (chart v) (chart (flipCoordinate i v))) →
    ∀ g : Q, g • Set.range chart=Set.range chart → g=1

theorem empty_edges_rigid_lifted_cubes (site : X→V)
    (free : ∀ (g : Q) (x : X),g • x=x → g=1) :
    RigidLiftedCubes (Q:=Q) site (fun _ _=>False) := by
  intro I _ _ chart _ on g fixes
  let o : I→Bool := fun _=>false
  have none (i : I) : False := on o i
  have single (v : I→Bool) : v=o := funext fun i=>(none i).elim
  have moved : g • chart o∈Set.range chart := fixes ▸ Set.smul_mem_smul_set ⟨o,rfl⟩
  obtain ⟨v,read⟩ := moved
  exact free g (chart o) ((congrArg chart (single v).symm).trans read).symm

@[instance_reducible] def bitSheetAction : MulAction Q (X×Bool) where
  smul g x := (g • x.1,x.2)
  one_smul x := Prod.ext (one_smul Q x.1) rfl
  mul_smul g h x := Prod.ext (mul_smul g h x.1) rfl

local instance instMulActionProdBool_wNCubeLiftedCubeRigidity : MulAction Q (X×Bool) := bitSheetAction

def bitSheetEdge (old fresh : X→X→Prop) (x y : X×Bool) : Prop :=
  (old x.1 y.1 ∧ x.2=y.2) ∨ (fresh x.1 y.1 ∧ x.2≠y.2)

private def cubeFace {I : Type} [DecidableEq I] (i : I) (a : Bool) (u : {j : I // j≠i}→Bool) :
    I→Bool := fun j=>if h : j=i then a else u ⟨j,h⟩

private theorem cube_face_range {I : Type} [DecidableEq I] (i : I) (a : Bool) (v : I→Bool) :
    v∈Set.range (cubeFace i a) ↔ v i=a := by
  constructor
  · rintro ⟨u,rfl⟩
    simp [cubeFace]
  · intro hi
    refine ⟨fun j=>v j.val,funext fun j=>?_⟩
    by_cases hj : j=i
    · subst j
      simp [cubeFace,hi]
    · simp [cubeFace,hj]

private theorem cube_face_injective {I : Type} [DecidableEq I] (i : I) (a : Bool) :
    Function.Injective (cubeFace i a) := by
  intro u v eq
  funext j
  simpa [cubeFace,j.property] using congrFun eq j.val

private theorem cube_face_flip {I : Type} [DecidableEq I] (i : I) (a : Bool)
    (u : {j : I // j≠i}→Bool) (j : {v : I // v≠i}) :
    cubeFace i a (flipCoordinate j u)=flipCoordinate j.val (cubeFace i a u) := by
  funext q
  by_cases atI : q=i
  · subst q
    simp [cubeFace,flipCoordinate,Function.update_of_ne j.property.symm]
  · by_cases atJ : q=j.val
    · subst q
      simp [cubeFace,flipCoordinate,j.property]
    · have diff : (⟨q,atI⟩ : {v : I // v≠i})≠j := fun eq=>atJ (congrArg Subtype.val eq)
      simp [cubeFace,flipCoordinate,Function.update_of_ne diff,Function.update_of_ne atJ,atI]

private theorem preserve_bit_slice {I J : Type} (chart : I→X×Bool) (r : J→I) (a : Bool)
    (slice : ∀ v,v∈Set.range r ↔ (chart v).2=a) (g : Q)
    (invariant : g • Set.range chart=Set.range chart) :
    g • Set.range (fun x=>(chart (r x)).1)=Set.range (fun x=>(chart (r x)).1) := by
  let A := Set.range (fun x=>(chart (r x)).1)
  have moves (h : Q) (keeps : h • Set.range chart=Set.range chart) : h • A⊆A := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    have hit : h • chart (r x)∈Set.range chart := keeps ▸ Set.smul_mem_smul_set ⟨r x,rfl⟩
    obtain ⟨y,equal⟩ := hit
    have value : (chart y).2=a := (congrArg Prod.snd equal).trans ((slice (r x)).mp ⟨x,rfl⟩)
    obtain ⟨z,read⟩ := (slice y).mpr value
    exact ⟨z,(congrArg (fun v=>(chart v).1) read).trans (congrArg Prod.fst equal)⟩
  have invert : g⁻¹ • Set.range chart=Set.range chart :=
    (congrArg (g⁻¹ • ·) invariant).symm.trans (inv_smul_smul g (Set.range chart))
  apply Set.Subset.antisymm (moves g invariant)
  intro x atX
  exact ⟨g⁻¹ • x,moves g⁻¹ invert (Set.smul_mem_smul_set atX),smul_inv_smul g x⟩

theorem bit_sheet_gluing_preserves_cube_rigidity
    (site : X→V) (old fresh : X→X→Prop)
    (rigid : RigidLiftedCubes (Q:=Q) site old)
    (noncrossing : ∀ x y z w : X,site y≠site z → site x≠site w →
      fresh x y → fresh x z → (old y w ∨ fresh y w) → (old z w ∨ fresh z w) → False) :
    RigidLiftedCubes (Q:=Q) (site ∘ Prod.fst) (bitSheetEdge old fresh) := by
  classical
  intro I _ _ chart inj on g invariant
  let bit (x : I→Bool) := (chart x).2
  let lift (x : I→Bool) := (chart x).1
  have reads {x y : I→Bool} (edge : bitSheetEdge old fresh (chart x) (chart y)) :
      old (lift x) (lift y) ∨ fresh (lift x) (lift y) := edge.elim (fun p=>.inl p.1) (fun p=>.inr p.1)
  have fresh_of_bit {x y : I→Bool} (edge : bitSheetEdge old fresh (chart x) (chart y))
      (different : bit y≠bit x) : fresh (lift x) (lift y) :=
    edge.elim (fun p=>(different p.2.symm).elim) (fun p=>p.1)
  have old_of_bit {x y : I→Bool} (edge : bitSheetEdge old fresh (chart x) (chart y))
      (same : bit x=bit y) : old (lift x) (lift y) :=
    edge.elim (fun p=>p.1) (fun p=>(p.2 same).elim)
  have single (x : I→Bool) (i j : I) (ne : i≠j) (hi : bit (flipCoordinate i x)≠bit x) :
      bit (flipCoordinate j x)=bit x := by
    by_contra hj
    have different : flipCoordinate i x≠flipCoordinate j x := by
      intro eq
      have bad := congrFun eq i
      cases hx : x i <;> simp [flipCoordinate,Function.update_of_ne ne,hx] at bad
    have diag : x≠flipCoordinate j (flipCoordinate i x) := by
      intro eq
      have bad := congrFun eq i
      cases hx : x i <;> simp [flipCoordinate,Function.update_of_ne ne,hx] at bad
    have bottom := reads (on (flipCoordinate i x) j)
    have top := reads (on (flipCoordinate j x) i)
    rw [flip_coordinates_commute ne x] at top
    exact noncrossing _ _ _ _ (fun same=>different (inj same)) (fun same=>diag (inj same))
      (fresh_of_bit (on x i) hi) (fresh_of_bit (on x j) hj) bottom top
  rcases boolean_cube_matching_cut bit single with uniform|⟨i,levels⟩
  · let o : I→Bool := fun _=>false
    let idFace : (I→Bool)→(I→Bool) := id
    have keeps := preserve_bit_slice chart idFace (bit o)
      (fun v=>⟨fun _=>uniform v o,fun _=>⟨v,rfl⟩⟩) g invariant
    exact rigid I lift inj (fun v j=>old_of_bit (on v j) (uniform _ _)) g keeps
  · let F := {j : I // j≠i}
    let r : (F→Bool)→(I→Bool) := cubeFace i false
    let c (u : F→Bool) : X := lift (r u)
    let o : I→Bool := fun _=>false
    have slice (x : I→Bool) : x∈Set.range r ↔ (chart x).2=bit o :=
      (cube_face_range i false x).trans (levels x o).symm
    have keeps := preserve_bit_slice chart r (bit o) slice g invariant
    have edges (u : F→Bool) (j : F) : old (c u) (c (flipCoordinate j u)) := by
      have same : bit (r u)=bit (r (flipCoordinate j u)) := (levels _ _).mpr (by simp [r,cubeFace])
      change old (lift (r u)) (lift (r (flipCoordinate j u)))
      rw [show r (flipCoordinate j u)=flipCoordinate j.val (r u) from cube_face_flip i false u j] at same ⊢
      exact old_of_bit (on (r u) j.val) same
    exact rigid F c (fun _ _ eq=>(cube_face_injective i false) (inj eq)) edges g keeps

theorem rigid_lifted_cubes_pullback {Y : Type} [MulAction Q Y]
    (site : X→V) (f : Y→X) (moves : ∀ (g : Q) y,f (g • y)=g • f y)
    {edge : X→X→Prop} (known : RigidLiftedCubes (Q:=Q) site edge)
    {lifted : Y→Y→Prop} (projects : ∀ {x y},lifted x y → edge (f x) (f y)) :
    RigidLiftedCubes (Q:=Q) (site ∘ f) lifted := by
  intro I _ _ chart distinct along g fixed
  apply known I (f ∘ chart) distinct (fun u j=>projects (along u j)) g
  have mapFix (a : Q) (stable : a • Set.range chart=Set.range chart) :
      a • Set.range (f ∘ chart) ⊆ Set.range (f ∘ chart) := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    have mem : a • chart u∈Set.range chart := stable ▸ Set.smul_mem_smul_set ⟨u,rfl⟩
    obtain ⟨v,hit⟩ := mem
    exact ⟨v,(congrArg f hit).trans (moves a (chart u))⟩
  have inverse : g⁻¹ • Set.range chart=Set.range chart :=
    (congrArg (g⁻¹ • ·) fixed).symm.trans (inv_smul_smul g (Set.range chart))
  refine Set.Subset.antisymm (mapFix g fixed) (fun x hx=>?_)
  exact ⟨g⁻¹ • x,mapFix g⁻¹ inverse (Set.smul_mem_smul_set hx),smul_inv_smul g x⟩

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.empty_edges_rigid_lifted_cubes
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.bit_sheet_gluing_preserves_cube_rigidity

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.rigid_lifted_cubes_pullback
