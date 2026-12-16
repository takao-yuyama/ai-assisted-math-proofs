import WNSurfaceGraphModels
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
variable {G H:Type} [Group G] [Group H] {g b:ℕ}

abbrev Name (g b:ℕ) := (Fin g⊕Fin g)⊕Fin b
def pairs (f:Name g b→G) : Handles g G := fun i=>(f (.inl (.inl i)),f (.inl (.inr i)))
def rimGen (f:Name g b→G) : Boundaries b G := f∘Sum.inr
def surfaceRel (f:Name g b→G) := letters (pairs f)*edges (rimGen f)
def surfRels (g b:ℕ) : Set (FreeGroup (Name g b)) := {surfaceRel FreeGroup.of}
abbrev Standard (g b:ℕ) := PresentedGroup (surfRels g b)
def base (d:Data g b G) : Name g b→G
  | .inl (.inl i) => (d.handle i).1
  | .inl (.inr i) => (d.handle i).2
  | .inr i => d.boundary i

theorem map_surfaceRel (k:G→*H) (f:Name g b→G) : k (surfaceRel f)=surfaceRel (k∘f) := by
  rw [surfaceRel,map_mul,map_letters,map_edges]; rfl

def standardGroupData (g b:ℕ) : Data g b (Standard g b) where
  handle := pairs PresentedGroup.of
  boundary := rimGen PresentedGroup.of
  rel := (map_surfaceRel (PresentedGroup.mk (surfRels g b)) FreeGroup.of).symm.trans
    (PresentedGroup.one_of_mem (Set.mem_singleton _))

noncomputable def standardLift (d:Data g b G) : Standard g b→*G :=
  PresentedGroup.toGroup (f:=base d) (fun r hr=>by
    obtain rfl := Set.mem_singleton_iff.mp hr
    rw [map_surfaceRel]
    have eq : (FreeGroup.lift (base d))∘FreeGroup.of=base d := by funext i; simp
    rw [eq]; exact d.rel)

theorem evaluates (d:Data g b G) (i:Name g b) : standardLift d (PresentedGroup.of i)=base d i := PresentedGroup.toGroup.of ..

noncomputable def standardModel (g b:ℕ) : Model (Standard g b) g b where
  param := {
    toFun := fun f=>(standardGroupData g b).map f
    invFun := standardLift
    left_inv := fun f=>by
      apply PresentedGroup.ext
      intro i
      rw [evaluates]; rcases i with (i|i)|i <;> rfl
    right_inv := fun d=>by
      apply Data.ext
      · funext i; apply Prod.ext
        · exact PresentedGroup.toGroup.of ..
        · exact PresentedGroup.toGroup.of ..
      · funext i; exact PresentedGroup.toGroup.of .. }
  natural := fun _ _=>rfl
#print axioms standardModel
end WellNestedWordProblem.SurfaceGraph
