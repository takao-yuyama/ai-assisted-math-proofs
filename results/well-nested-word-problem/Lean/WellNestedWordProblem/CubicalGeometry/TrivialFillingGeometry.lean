import WellNestedWordProblem.CubicalGeometry.FilledThreeSquareCorner
import WellNestedWordProblem.CubicalGeometry.FilledWallDimension
import WellNestedWordProblem.CubicalGeometry.WallContactGeometry

/-! The original dual cube graph is a filling with the trivial
kernel. Its cells and links need no separation, and integrating
a closed edge reading gives all the loop relations. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.LinkOrbit WellNestedWordProblem.CubicalGeometry.LinkProducts
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2300000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

private theorem trivial_orbit_injective {A X : Type} [Group A] [MulAction A X] :
    Function.Injective (Quotient.mk (MulAction.orbitRel (⊥ : Subgroup A) X)) := by
  intro x y eq
  obtain ⟨g,read⟩ := Quotient.exact eq
  change g.val • y=x at read
  have one : g.val=1 := g.property
  rw [one,one_smul] at read
  exact read.symm

theorem trivial_filling_embeds_cells : CellsEmbedded seeds (⊥ : Subgroup G) := by
  intro c _ a _ b _ n membership eq
  have one : n=1 := membership
  rwa [one,translateChoice_one] at eq

theorem trivial_filling_link_flag (disc : Discrete seeds) : OrbitLinkFlag seeds disc (⊥ : Subgroup G) := by
  classical
  let _ := germAction disc
  apply flag_from_lifted_germs disc (⊥ : Subgroup G)
  intro A e atE clique
  let f (u : A) : Germ seeds := u.val.out
  have reads (u : A) : (⟦f u⟧ : Orbit (⊥ : Subgroup G) (Germ seeds))=u.val := Quotient.out_eq _
  have adjacent {a b : Germ seeds}
      (read : Edge (⊥ : Subgroup G) (germGraph seeds) ⟦a⟧ ⟦b⟧) : (germGraph seeds).Adj a b := by
    obtain ⟨x,y,hx,hy,edge⟩ := read
    have ax := trivial_orbit_injective hx
    have by_ := trivial_orbit_injective hy
    rwa [ax,by_] at edge
  refine ⟨f,?_,?_⟩
  · intro u
    refine ⟨reads u,?_⟩
    by_cases equal : (⟦e⟧ : Orbit (⊥ : Subgroup G) (Germ seeds))=u.val
    · exact .inl (trivial_orbit_injective (equal.trans (reads u).symm))
    · apply Or.inr
      apply adjacent
      rw [reads u]
      exact clique _ atE u.val u.property equal
  · intro u v ne
    apply adjacent
    rw [reads u,reads v]
    exact clique u.val u.property v.val v.property (fun eq=>ne (Subtype.ext eq))

theorem trivial_filling_unique_clique (disc : Discrete seeds) (n : ℕ) :
    (germSystem disc).UniqueClique (⊥ : Subgroup G) n := by
  intro a b _ _ align
  refine ⟨1,rfl,fun i=>?_⟩
  obtain ⟨g,mem,eq⟩ := align i
  have h : g=1 := mem
  rwa [h] at eq

theorem trivial_filling_cubical_loops (disc : Discrete seeds) :
    CubicalOrbitLoops seeds disc (⊥ : Subgroup G) := by
  let _ := vertexAction disc
  intro u s loop
  have normalized := loop_in_square_closure (principalGrading seeds) (H:=(⊥ : Subgroup G))
    (fun A _ f closed _=>?_ ) loop
  · refine Subgroup.normalClosure_le_normal (fun w h=>Subgroup.subset_normalClosure ?_) normalized
    cases h with
    | back e => exact Or.inl ⟨_,_,e,rfl⟩
    | translate g e => exact Or.inr (Or.inl ⟨g,_,_,e,rfl⟩)
    | square ab bd ac cd bc ad =>
      exact Or.inr (Or.inr ⟨_,_,_,_,actual_square ab bd ac cd bc ad,ad,bc,ab,bd,ac,cd,rfl⟩)
  · let p := potential (principalGrading seeds) f
    let q : Orbit (⊥ : Subgroup G) (Vertices seeds)→A :=
      Quotient.lift p (fun _ _ eq=>congrArg p (trivial_orbit_injective (Quotient.sound eq)))
    exact ⟨q,fun {_ _} e=>integrate (principalGrading seeds) f closed e⟩

theorem trivial_filling_projected_corner_crosses (disc : Discrete seeds)
    {e f : FilledOrbitGerm disc (⊥ : Subgroup G)} (contact : FilledCornerTouch disc (⊥ : Subgroup G) e f) :
    WallCrosses (edgeWall e.out.edge) (edgeWall f.out.edge) := by
  let _ := germAction disc
  obtain ⟨_,_,x,y,z,w,xy,yw,xz,zw,diff,diag,eRead,_,fRead,_⟩ := contact
  have eEq : e.out=(⟨x,y,xy⟩ : Germ seeds) :=
    trivial_orbit_injective ((Quotient.out_eq e).trans eRead)
  have fEq : f.out=(⟨x,z,xz⟩ : Germ seeds) :=
    trivial_orbit_injective ((Quotient.out_eq f).trans fRead)
  exact eEq.symm ▸ fEq.symm ▸ walls_at_square_cross xy xz yw zw diff diag

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.trivial_filling_cubical_loops
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.trivial_filling_link_flag
