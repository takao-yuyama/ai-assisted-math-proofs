import WellNestedWordProblem.CubicalGeometry.FilledEmbeddedLinks

/-! Directed edges of a filled complex retain the complete
orbit of the original germ. This keeps track of incidences
when the endpoint graph forgets possible parallel edges. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

abbrev FilledOrbitGerm :=
  letI := germAction disc
  Orbit K (Germ seeds)

def filledGerm (e : Germ seeds) : FilledOrbitGerm disc K :=
  letI := germAction disc
  Quotient.mk (MulAction.orbitRel K (Germ seeds)) e

def filledGermSource : FilledOrbitGerm disc K→FilledOrbitVertex disc K :=
  letI := germAction disc
  letI := vertexAction disc
  Quotient.map Germ.base (by
    rintro e f ⟨k,eq⟩
    exact ⟨k,congrArg Germ.base eq⟩)

def filledGermTarget : FilledOrbitGerm disc K→FilledOrbitVertex disc K :=
  letI := germAction disc
  letI := vertexAction disc
  Quotient.map Germ.tip (by
    rintro e f ⟨k,eq⟩
    exact ⟨k,congrArg Germ.tip eq⟩)

def reverseGerm (e : Germ seeds) : Germ seeds := ⟨e.tip,e.base,e.edge.symm⟩

def reverseFilledGerm : FilledOrbitGerm disc K→FilledOrbitGerm disc K :=
  letI := germAction disc
  Quotient.map reverseGerm (by
    rintro e f ⟨k,eq⟩
    exact ⟨k,congrArg reverseGerm eq⟩)

@[simp] theorem filled_germ_source (e : Germ seeds) :
    filledGermSource disc K (filledGerm disc K e)=filledVertex disc K e.base := rfl

@[simp] theorem filled_germ_target (e : Germ seeds) :
    filledGermTarget disc K (filledGerm disc K e)=filledVertex disc K e.tip := rfl

@[simp] theorem filled_germ_reverse (e : Germ seeds) :
    reverseFilledGerm disc K (filledGerm disc K e)=filledGerm disc K (reverseGerm e) := rfl

@[simp] theorem filled_germ_reverse_source (e : FilledOrbitGerm disc K) :
    filledGermSource disc K (reverseFilledGerm disc K e)=filledGermTarget disc K e := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
  rfl

@[simp] theorem filled_germ_reverse_target (e : FilledOrbitGerm disc K) :
    filledGermTarget disc K (reverseFilledGerm disc K e)=filledGermSource disc K e := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
  rfl

theorem filled_germ_reverse_involutive : Function.Involutive (reverseFilledGerm disc K) := by
  intro e
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
  rfl

theorem filled_germ_is_adjacent (e : FilledOrbitGerm disc K) :
    FilledOrbitAdj disc K (filledGermSource disc K e) (filledGermTarget disc K e) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
  exact ⟨a.base,a.tip,a.edge,rfl,rfl⟩

theorem filled_germ_lift_at_source (e : FilledOrbitGerm disc K) (x : Vertices seeds)
    (source : filledGermSource disc K e=filledVertex disc K x) :
    ∃ a : Germ seeds,filledGerm disc K a=e ∧ a.base=x := by
  let _ := vertexAction disc
  let _ := germAction disc
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
  change (⟦a.base⟧ : FilledOrbitVertex disc K)=⟦x⟧ at source
  obtain ⟨k,atBase⟩ := Quotient.exact source.symm
  exact ⟨k.val • a,Quotient.sound ⟨k,rfl⟩,atBase⟩

theorem filled_adjacency_has_germ {x y : FilledOrbitVertex disc K} (e : FilledOrbitAdj disc K x y) :
    ∃ a : FilledOrbitGerm disc K,filledGermSource disc K a=x ∧ filledGermTarget disc K a=y := by
  obtain ⟨u,v,uv,rfl,rfl⟩ := e
  exact ⟨filledGerm disc K ⟨u,v,uv⟩,rfl,rfl⟩

variable {B : Type} [Group B]

theorem filled_orbit_loop_value (loops : CubicalOrbitLoops seeds disc K)
    (f : Vertices seeds→Vertices seeds→B) (closed : Closed (principalGrading seeds) f) :
    let _ := vertexAction disc
    (∀ (k : K) {x y},(principalGrading seeds).edge x y → f (k.val • x) (k.val • y)=f x y) →
      ∀ {u} {s : List (Vertices seeds×Vertices seeds)},
        OrbitWalk (principalGrading seeds) K u u s → (s.map (fun e=>f e.1 e.2)).prod=1 := by
  let _ := vertexAction disc
  dsimp only
  intro invariant u s path
  let read := FreeGroup.lift (fun e : Vertices seeds×Vertices seeds=>f e.1 e.2)
  have kills : Subgroup.normalClosure (cellRelations seeds disc K)≤read.ker := by
    apply Subgroup.normalClosure_le_normal
    intro word h
    rcases h with ⟨x,y,e,rfl⟩|⟨k,x,y,e,rfl⟩|⟨x,y,z,w,_,away,ne,xy,yw,xz,zw,rfl⟩
    · change read (letter y x*letter x y)=1
      simp only [read,letter,map_mul,FreeGroup.lift_apply_of,closed.inverse e,inv_mul_cancel]
    · change read (letter (k.val • x) (k.val • y)*(letter x y)⁻¹)=1
      simp only [read,letter,map_mul,map_inv,FreeGroup.lift_apply_of,invariant k e,mul_inv_cancel]
    · change read ((letter x y*letter y w)*(letter x z*letter z w)⁻¹)=1
      simp only [read,letter,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one]
      exact closed.square xy yw xz zw ne away
  have value := MonoidHom.mem_ker.mp (kills (loops u s path))
  simpa only [map_list_prod,List.map_map,Function.comp_def,FreeGroup.lift_apply_of,read] using value

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_germ_lift_at_source
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_orbit_loop_value
