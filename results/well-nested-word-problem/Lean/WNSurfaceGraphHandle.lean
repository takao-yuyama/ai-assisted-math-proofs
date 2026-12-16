import WNSurfaceGraphParameters
/-! Identifying two boundaries of the same connected orientable piece
with opposite orientations adds one handle. -/
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
variable {G:Type} [Group G] {g b:ℕ}

structure Bend (g b:ℕ) (G:Type) [Group G] where
  piece : Data g (b+2) G
  stable : G
  opposite : piece.boundary (Fin.last (b+1))=conj stable (piece.boundary (Fin.last b).castSucc)⁻¹

def rim (u:Boundaries (b+2) G) := Fin.init (Fin.init u)
def firstOfPair (u:Boundaries (b+2) G) := u (Fin.last b).castSucc
theorem rim_edges (u:Boundaries (b+2) G) :
    edges u=(edges (rim u)*firstOfPair u)*u (Fin.last (b+1)) := by
  rw [edges_init u,edges_init (Fin.init u)]
  rfl

theorem cp_cross (s:G) (x:G×G) : cross (cp s x).1 (cp s x).2=conj s (cross x.1 x.2) := by
  unfold cp cross conj; group

def bend (x:Bend g b G) : Data (g+1) b G where
  handle := Fin.snoc x.piece.handle (cp (edges (rim x.piece.boundary)) (firstOfPair x.piece.boundary,x.stable))
  boundary := rim x.piece.boundary
  rel := by
    have h := x.piece.rel
    rw [rim_edges,x.opposite] at h
    rw [letters_snoc,cp_cross]
    simpa [firstOfPair,conj,cross,mul_assoc] using h

def unbend (x:Data (g+1) b G) : Bend g b G := by
  let q := cp (edges x.boundary)⁻¹ (x.handle (Fin.last g))
  let u : Boundaries (b+2) G := Fin.snoc (Fin.snoc x.boundary q.1) (conj q.2 q.1⁻¹)
  have crossq : cross q.1 q.2=conj (edges x.boundary)⁻¹ (cross (x.handle (Fin.last g)).1 (x.handle (Fin.last g)).2) := cp_cross .. 
  refine ⟨⟨Fin.init x.handle,u,?_⟩,q.2,?_⟩
  · have h := x.rel; rw [letters_init x.handle] at h
    change letters _ * edges (Fin.snoc (Fin.snoc _ _) _)=1
    rw [edges_snoc,edges_snoc]
    have r : (edges x.boundary*q.1)*conj q.2 q.1⁻¹=(edges x.boundary)*cross q.1 q.2 := by simp [conj,cross,mul_assoc]
    rw [r,crossq]
    simpa [conj,mul_assoc] using h
  · simp [u]

@[ext] theorem Bend.ext {x y:Bend g b G} (hp:x.piece=y.piece) (hs:x.stable=y.stable) : x=y := by cases x; cases y; simp_all

theorem bend_unbend (x:Data (g+1) b G) : bend (unbend x)=x := by
  apply Data.ext
  · change Fin.snoc (Fin.init x.handle) (cp _ (_,_))=x.handle
    simp only [unbend,rim,firstOfPair,Fin.init_snoc,Fin.snoc_castSucc,Fin.snoc_last,Prod.mk.eta,cp_back,Fin.snoc_init_self]
  · change rim (Fin.snoc (Fin.snoc _ _) _)=x.boundary
    simp only [rim,Fin.init_snoc]

theorem unbend_bend (x:Bend g b G) : unbend (bend x)=x := by
  have p := x.opposite
  apply Bend.ext
  · apply Data.ext
    · simp only [unbend,bend,Fin.init_snoc]
    · change Fin.snoc (Fin.snoc (rim x.piece.boundary) _) _=x.piece.boundary
      simp only [bend,Fin.snoc_last,cp_inv]
      change Fin.snoc (Fin.snoc (Fin.init (Fin.init x.piece.boundary)) ((Fin.init x.piece.boundary) (Fin.last b))) _=x.piece.boundary
      rw [Fin.snoc_init_self,firstOfPair,←p,Fin.snoc_init_self]
  · simp only [unbend,bend,Fin.snoc_last,cp_inv]

def handleAddition : Bend g b G ≃ Data (g+1) b G := ⟨bend,unbend,unbend_bend,bend_unbend⟩
#print axioms handleAddition
end WellNestedWordProblem.SurfaceGraph
