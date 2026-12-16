import Mathlib.Algebra.Group.Basic

/-! Nonabelian integration of square relations in a graded graph.
Every two downward steps from the same vertex complete a diamond.
Consequently the product along any path depends only on its endpoints. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths
variable {V A : Type} [Group A]

structure Graded (V : Type) where
  edge : V → V → Prop
  symm : ∀{x y},edge x y → edge y x
  level : V → Nat
  layers : ∀{x y},edge x y → level x+1=level y ∨ level y+1=level x
  down : ∀y,level y≠0 → ∃x,edge x y ∧ level x+1=level y
  diamond : ∀{y x z},edge x y → edge z y → level x+1=level y → level z+1=level y → x≠z →
    ∃d,edge d x ∧ edge d z ∧ level d+1=level x

structure Closed (B : Graded V) (f : V → V → A) : Prop where
  inverse : ∀{x y},B.edge x y → f y x=(f x y)⁻¹
  square : ∀{a b c d},B.edge a b → B.edge b d → B.edge a c → B.edge c d →
    b≠c → a≠d → f a b*f b d=f a c*f c d

noncomputable def potential (B : Graded V) (f : V → V → A) (y : V) : A :=
  if h : B.level y=0 then 1 else
    potential B f (B.down y h).choose*f (B.down y h).choose y
termination_by B.level y
decreasing_by
  have := (B.down y h).choose_spec.2
  omega

theorem potential_up (B : Graded V) (f : V → V → A) (cl : Closed B f)
    (y x : V) (edge : B.edge x y) (up : B.level x+1=B.level y) :
    potential B f x*f x y=potential B f y := by
  have calcUp (n) (y x : V) (hy : B.level y=n) (e : B.edge x y) (inc : B.level x+1=B.level y) :
      potential B f x*f x y=potential B f y := by
    induction n using Nat.strongRecOn generalizing x y with
    | ind n prev =>
      have nz : B.level y≠0 := by omega
      let z := (B.down y nz).choose
      obtain ⟨zy,iz⟩ := (B.down y nz).choose_spec
      change B.edge z y at zy
      change B.level z+1=B.level y at iz
      have rec_ : potential B f y=potential B f z*f z y := by rw [potential]; simp [nz,z]
      rw [rec_]
      by_cases eq : x=z
      · rw [eq]
      · obtain ⟨d,dx,dz,id⟩ := B.diamond e zy inc iz eq
        have p1 := prev (B.level x) (by omega) x d rfl dx id
        have p2 := prev (B.level z) (by omega) z d rfl dz (by omega)
        have ne : d≠y := fun same => by rw [same] at id; omega
        rw [←p1,←p2,mul_assoc,mul_assoc,cl.square dx e dz zy eq ne]
  exact calcUp _ y x rfl edge up

theorem integrate (B : Graded V) (f : V → V → A) (cl : Closed B f) {x y : V} (edge : B.edge x y) :
    potential B f x*f x y=potential B f y := by
  rcases B.layers edge with up|down
  · exact potential_up B f cl y x edge up
  · have rev := potential_up B f cl x y (B.symm edge) down
    rw [cl.inverse edge] at rev
    rw [←rev,mul_assoc,inv_mul_cancel,mul_one]

#print axioms integrate
end WellNestedWordProblem.CubicalGeometry.SquarePaths
