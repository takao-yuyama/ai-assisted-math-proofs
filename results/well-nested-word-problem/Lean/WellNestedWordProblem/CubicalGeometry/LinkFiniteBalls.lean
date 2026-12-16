import WellNestedWordProblem.CubicalGeometry.LinkOrbitCliques
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! A graph with finitely many vertex and oriented-edge orbits and
finite vertex stabilizers is locally finite. A single finite set of
nonidentity group elements controls all identifications in balls of a
specified radius for a normal subgroup. -/
namespace WellNestedWordProblem.CubicalGeometry.LinkOrbit
variable {V H : Type} [Group H] [MulAction H V]

theorem finite_transporters (x y : V) (fin : Finite (MulAction.stabilizer H x)) : {g:H | g•x=y}.Finite := by
  classical
  by_cases yes : ∃h:H,h•x=y
  · obtain ⟨h,eq⟩ := yes
    let dest := {g:H | g•x=y}
    let embed (g : dest) : MulAction.stabilizer H x := ⟨h⁻¹*g.val,by
      change (h⁻¹*g.val)•x=x
      rw [mul_smul,g.property,←eq,inv_smul_smul]⟩
    have inj : Function.Injective embed := fun a b e => Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
    exact Finite.of_injective embed inj
  · have zero : {g:H | g•x=y}=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun g p => yes ⟨g,p⟩)
    rw [zero]; exact Set.finite_empty

theorem finite_neighbors (E : SimpleGraph V) (F : Finset (V×V))
    (cover : ∀x y,E.Adj x y → ∃h:H,(h•x,h•y)∈F) (x : V) (fin : Finite (MulAction.stabilizer H x)) :
    {y | E.Adj x y}.Finite := by
  classical
  let candidates (p : V×V) := (fun h:H => h⁻¹•p.2) '' {h:H | h•x=p.1}
  have finite (p : F) : (candidates p.val).Finite := (finite_transporters x p.val.1 fin).image _
  apply (Set.finite_iUnion finite).subset
  intro y near
  obtain ⟨h,hit⟩ := cover x y near
  exact Set.mem_iUnion.mpr ⟨⟨_,hit⟩,h,rfl,inv_smul_smul h y⟩

def ball (E : SimpleGraph V) (x : V) (n : Nat) : Set V := {y | ∃p : E.Walk x y,p.length≤n}

theorem finite_ball (E : SimpleGraph V) (local_ : ∀x,{y | E.Adj x y}.Finite) (x : V) (n : Nat) : (ball E x n).Finite := by
  classical
  induction n generalizing x with
  | zero =>
    apply (Set.finite_singleton x).subset
    rintro y ⟨p,hp⟩
    cases p with
    | nil => rfl
    | cons e p => simp at hp
  | succ n ih =>
    let next := {y | E.Adj x y}
    have _ := (local_ x).fintype
    have union := Set.finite_iUnion (fun y : next => ih y.val)
    apply ((Set.finite_singleton x).union union).subset
    rintro y ⟨p,lp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons e p => exact Or.inr (Set.mem_iUnion.mpr ⟨⟨_,e⟩,p,by simpa using lp⟩)

theorem finite_forbidden (E : SimpleGraph V) (move : ∀(g:H) {x y},E.Adj x y → E.Adj (g•x) (g•y))
    (R : Finset V) (verts : ∀x,∃h:H,h•x∈R) (F : Finset (V×V)) (edges : ∀x y,E.Adj x y → ∃h:H,(h•x,h•y)∈F)
    (stabs : ∀x : V,Finite (MulAction.stabilizer H x)) (n : Nat) :
    ∃bad : Finset H,1∉bad ∧ ∀K : Subgroup H, K.Normal → (∀h∈bad,h∉K) → ShortInjective K E n := by
  classical
  have local_ := fun x => finite_neighbors E F edges x (stabs x)
  let near (x : V) : Set H := {h | h•x∈ball E x n}
  have bound (x : V) : (near x).Finite := by
    have _ := (finite_ball E local_ x n).fintype
    have many := Set.finite_iUnion (fun y : ball E x n => finite_transporters x y.val (stabs x))
    apply many.subset
    intro g hg
    exact Set.mem_iUnion.mpr ⟨⟨g•x,hg⟩,rfl⟩
  have finiteBad := Set.finite_iUnion (fun x:R => bound x.val)
  let bad := finiteBad.toFinset.erase 1
  refine ⟨bad,Finset.notMem_erase _ _,?_⟩
  intro K normal avoids x y eq path len
  obtain ⟨g,ge⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact eq.symm))
  by_contra different
  obtain ⟨h,hr⟩ := verts x
  let z := h*g.val*h⁻¹
  have loc : z•(h•x)=h•y := by simp [z,mul_smul,show g.val•x=y from ge]
  have nz : z≠1 := by
    intro e; rw [e,one_smul] at loc
    exact different ((MulAction.injective h) loc)
  let hom : E→g E := ⟨(h•·),move h⟩
  have member : z∈near (h•x) := by
    change z•(h•x)∈ball E (h•x) n
    rw [loc]
    exact ⟨path.map hom,by simpa using len⟩
  have bad_ : z∈bad := Finset.mem_erase.mpr ⟨nz,finiteBad.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨_,hr⟩,member⟩)⟩
  exact avoids z bad_ (normal.conj_mem _ g.property _)

#print axioms finite_forbidden
end WellNestedWordProblem.CubicalGeometry.LinkOrbit
