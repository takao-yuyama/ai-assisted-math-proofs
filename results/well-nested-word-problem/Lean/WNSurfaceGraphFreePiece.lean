import WNSurfaceGraphStandard
import WNSurfaceGraphJoin
/-! A compact orientable surface of positive boundary count is free,
with the last boundary represented by the inverse of the product of the
handle commutators and the other boundary generators. -/
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
variable {A G H:Type} [Group A] [Group G] [Group H]

def leaveOne (x:Handles g G) (u:Boundaries b G) : Data g (b+1) G where
  handle := x
  boundary := Fin.snoc u (letters x*edges u)⁻¹
  rel := by rw [edges_snoc,←mul_assoc,mul_inv_cancel]

theorem restore (d:Data g (b+1) G) : leaveOne d.handle (Fin.init d.boundary)=d := by
  apply Data.ext
  · rfl
  change Fin.snoc (Fin.init d.boundary) (letters d.handle*edges (Fin.init d.boundary))⁻¹=d.boundary
  rw [accumulated,inv_inv,Fin.snoc_init_self]

def freeBasis (g b:ℕ) : Data g (b+1) (FreeGroup (Name g b)) := leaveOne (pairs FreeGroup.of) (rimGen FreeGroup.of)
def freeValues (d:Data g (b+1) G) : Name g b→G
  | .inl (.inl i) => (d.handle i).1
  | .inl (.inr i) => (d.handle i).2
  | .inr j => (Fin.init d.boundary) j

def freeModel (g b:ℕ) : Model (FreeGroup (Name g b)) g (b+1) where
  param := {
    toFun := fun f=>(freeBasis g b).map f
    invFun := fun d=>FreeGroup.lift (freeValues d)
    left_inv := fun f=>by
      apply FreeGroup.ext_hom
      intro i
      rcases i with (a|a)|j
      · simp [freeValues,freeBasis,leaveOne,pairs,Data.map,pairMap]
      · simp [freeValues,freeBasis,leaveOne,pairs,Data.map,pairMap]
      · simp [freeValues,freeBasis,leaveOne,rimGen,Data.map,Fin.init]
    right_inv := fun d=>by
      let x := (freeBasis g b).map (FreeGroup.lift (freeValues d))
      have handle : x.handle=d.handle := by
        funext i; simp [x,freeBasis,leaveOne,pairs,Data.map,pairMap,freeValues]
      have rim : Fin.init x.boundary=Fin.init d.boundary := by
        funext j; simp [x,freeBasis,leaveOne,rimGen,Data.map,Fin.init,freeValues]
      calc x = leaveOne x.handle (Fin.init x.boundary) := (restore x).symm
           _ = leaveOne d.handle (Fin.init d.boundary) := by rw [handle,rim]
           _ = d := restore d }
  natural := fun _ _=>rfl

noncomputable def freePiece (m:Model A g (b+1)) : A≃*FreeGroup (Name g b) := m.compare (freeModel g b)
#print axioms freePiece
end WellNestedWordProblem.SurfaceGraph
