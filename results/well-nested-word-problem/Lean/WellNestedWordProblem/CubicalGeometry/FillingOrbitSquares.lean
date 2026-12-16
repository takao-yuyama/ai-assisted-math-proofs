import WellNestedWordProblem.CubicalGeometry.MedianGrading
import WellNestedWordProblem.CubicalGeometry.SquareOrbit
import WellNestedWordProblem.CubicalGeometry.LongFillings
import WellNestedWordProblem.CubicalGeometry.FillingNormalWords

/-! Orbit exactness for the actual normal filling kernel. Every hole is
a conjugate of an element of a pointwise cell stabilizer. This gives a
fixed vertex in the principal component for every such generator and
makes the square integration descend to the cubical orbit. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

@[instance_reducible] def vertexAction (disc : Discrete seeds) : MulAction G (Vertices seeds) where
  smul g v := ⟨translateChoice g v.val,principal_component_invariant disc g v.property⟩
  one_smul v := Subtype.ext (translateChoice_one v.val)
  mul_smul g h v := Subtype.ext (translateChoice_mul g h v.val).symm

def KernelGeneratedByFixers (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) : Prop :=
  let _ := vertexAction disc
  Subgroup.closure {g : K | ∃x : Vertices seeds,g•x=x}=⊤

theorem filling_generated_by_fixers (disc : Discrete seeds) (L : LocalFamily seeds)
    (F : Family (fun r : L.cells => pointGroup r.val)) (K : ∀r : L.cells,Subgroup (pointGroup r.val))
    (bad : ∀c : F.configs,Finset (setwise G c.val)) (f : Filling F K bad) :
    KernelGeneratedByFixers seeds disc f.kernel := by
  classical
  let _ := vertexAction disc
  let P (c : F.configs) := setwise G c.val
  let N (c : F.configs) := (f.N c).toSubgroup
  let S := {g : f.kernel | ∃x : Vertices seeds,g•x=x}
  have relation : relations P N=f.relations := by
    ext x
    exact ⟨fun ⟨i,z,eq⟩ => ⟨i,z.val,z.property,eq⟩,fun ⟨i,z,mem,eq⟩ => ⟨i,⟨z,mem⟩,eq⟩⟩
  have liftHole (u : Hole P N) : ∃z : f.kernel,z.val=u.effect ∧ z∈S := by
    have raw : (u.h.val.val:G)∈f.relations := ⟨u.i,u.h.val,u.h.property,rfl⟩
    have belong : u.effect∈f.kernel := Subgroup.Normal.conj_mem inferInstance _ (Subgroup.subset_normalClosure raw) _
    obtain ⟨r,t,k,_,eq⟩ := f.relations_incident raw
    obtain ⟨v,member,_,_,_,_⟩ := (L.good r.val r.property).1
    let base : Vertices seeds := ⟨v,(L.good r.val r.property).2 v member⟩
    have fix : (k.val:G)•base=base := by apply Subtype.ext; exact mem_pointGroup.mp k.property v member
    have move : u.effect=(u.r*t)*k.val*(u.r*t)⁻¹ := by rw [Hole.effect,←eq]; group
    refine ⟨⟨_,belong⟩,rfl,(u.r*t)•base,?_⟩
    change u.effect•((u.r*t)•base)=(u.r*t)•base
    rw [move,mul_smul,inv_smul_smul,mul_smul,fix]
  have liftList (fs : List (Hole P N)) : ∃z : f.kernel,z.val=product fs ∧ z∈Subgroup.closure S := by
    induction fs with
    | nil => exact ⟨1,rfl,(Subgroup.closure S).one_mem⟩
    | cons a r ih =>
      obtain ⟨x,hx,xS⟩ := liftHole a
      obtain ⟨y,hy,mem⟩ := ih
      exact ⟨x*y,by change x.val*y.val=a.effect*product r; rw [hx,hy],
        (Subgroup.closure S).mul_mem (Subgroup.subset_closure xS) mem⟩
  apply top_unique
  intro z _
  obtain ⟨fs,size⟩ := (in_kernel_iff (P:=P) (N:=N) z.val).mp (by rw [relation]; exact z.property)
  obtain ⟨x,e,mem⟩ := liftList fs
  exact (Subtype.ext (e.trans size) : x=z) ▸ mem

def OrbitSquareExact (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) : Prop :=
  let _ := vertexAction disc
  ∀(A : Type) [Group A] (f : Vertices seeds → Vertices seeds → A), WellNestedWordProblem.CubicalGeometry.SquarePaths.Closed (principalGrading seeds) f →
  (∀(g : K) {x y : Vertices seeds},(dualGraph seeds).Adj x.val y.val → f (g•x) (g•y)=f x y) →
  ∃F : Quotient (MulAction.orbitRel K (Vertices seeds)) → A, ∀{x y : Vertices seeds},
    (dualGraph seeds).Adj x.val y.val → F ⟦x⟧*f x y=F ⟦y⟧

theorem filling_orbit_exact (disc : Discrete seeds) (L : LocalFamily seeds)
    (F : Family (fun r : L.cells => pointGroup r.val)) (K : ∀r : L.cells,Subgroup (pointGroup r.val))
    (bad : ∀c : F.configs,Finset (setwise G c.val)) (f : Filling F K bad) : OrbitSquareExact seeds disc f.kernel := by
  let _ := vertexAction disc
  let root : Vertices seeds := ⟨principal seeds 1,.refl _⟩
  intro A _ φ closed inv
  apply WellNestedWordProblem.CubicalGeometry.SquarePaths.descend (principalGrading seeds) root _ _ (filling_generated_by_fixers disc L F K bad f) φ closed inv
  · intro x z
    exact Subtype.ext (x.property.dist_eq_zero_iff.mp z).symm
  · intro h x y e
    exact translate_edge h.val e

#print axioms filling_orbit_exact
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
