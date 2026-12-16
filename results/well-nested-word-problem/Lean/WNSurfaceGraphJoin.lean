import WNSurfaceGraphParameters
/-! Identifying one boundary of each of two orientable surface pieces
adds their genera and removes exactly the two identified boundaries. -/
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
variable {G:Type} [Group G]

structure Join (g h b c:ℕ) (G:Type) [Group G] where
  fst : Data g (b+1) G
  snd : Data h (c+1) G
  opposite : snd.boundary (Fin.last c)=(fst.boundary (Fin.last b))⁻¹

variable {g h b c:ℕ}
def initial (x:Fin (m+n)→α) : Fin m→α := x∘Fin.castAdd n
def terminal (x:Fin (m+n)→α) : Fin n→α := x∘Fin.natAdd m
theorem halves (x:Fin (m+n)→α) : Fin.append (initial x) (terminal x)=x := Fin.append_castAdd_natAdd
@[simp] theorem initial_append (x:Fin m→α) (y:Fin n→α) : initial (Fin.append x y)=x := funext (Fin.append_left x y)
@[simp] theorem terminal_append (x:Fin m→α) (y:Fin n→α) : terminal (Fin.append x y)=y := funext (Fin.append_right x y)

theorem accumulated (x:Data g (b+1) G) : letters x.handle*edges (Fin.init x.boundary)=(x.boundary (Fin.last b))⁻¹ := by
  have e := x.rel
  rw [edges_init x.boundary,←mul_assoc] at e
  exact eq_inv_of_mul_eq_one_left e

def combine (x:Join g h b c G) : Data (g+h) (b+c) G where
  handle := Fin.append x.fst.handle (cpH (edges (Fin.init x.fst.boundary)) x.snd.handle)
  boundary := Fin.append (Fin.init x.fst.boundary) (Fin.init x.snd.boundary)
  rel := by
    rw [letters_append,cp_letters,edges_append]
    let u := edges (Fin.init x.fst.boundary)
    let v := edges (Fin.init x.snd.boundary)
    have e : (letters x.fst.handle*u)*(letters x.snd.handle*v)=1 := by
      rw [show letters x.fst.handle*u=_ from accumulated x.fst,show letters x.snd.handle*v=_ from accumulated x.snd,x.opposite,inv_inv,inv_mul_cancel]
    simpa [u,v,conj,mul_assoc] using e

def split (x:Data (g+h) (b+c) G) : Join g h b c G := by
  let l : Handles g G := initial x.handle
  let r : Handles h G := terminal x.handle
  let u : Boundaries b G := initial x.boundary
  let v : Boundaries c G := terminal x.boundary
  let p := letters l*edges u
  let y := cpH (edges u)⁻¹ r
  have valid : (letters l*letters r)*(edges u*edges v)=1 := by
    rw [←letters_append,←edges_append,show Fin.append l r=x.handle from halves _,show Fin.append u v=x.boundary from halves _]
    exact x.rel
  have other : p*(letters y*edges v)=1 := by simpa [p,y,cp_letters,conj,mul_assoc] using valid
  refine ⟨⟨l,Fin.snoc u p⁻¹,?_⟩,⟨y,Fin.snoc v p,?_⟩,?_⟩
  · rw [edges_snoc,←mul_assoc]; exact mul_inv_cancel _
  · rw [edges_snoc,←mul_assoc,eq_inv_of_mul_eq_one_right other,inv_mul_cancel]
  · simp

@[ext] theorem Join.ext {x y:Join g h b c G} (hl:x.fst=y.fst) (hr:x.snd=y.snd) : x=y := by cases x; cases y; simp_all

theorem combine_split (x:Data (g+h) (b+c) G) : combine (split x : Join g h b c G)=x := by
  apply Data.ext
  · change Fin.append (initial x.handle) (cpH _ (cpH _ (terminal x.handle)))=x.handle
    simp only [split,Fin.init_snoc]
    have undo (s:G) (y:Handles h G) : cpH s (cpH s⁻¹ y)=y := funext (fun i=>cp_back _ _)
    rw [undo,halves]
  · simp only [combine,split,Fin.init_snoc,halves]

theorem split_combine (x:Join g h b c G) : split (combine x)=x := by
  have l := accumulated x.fst
  have r := x.opposite
  apply Join.ext
  · apply Data.ext
    · exact initial_append _ _
    · change Fin.snoc (initial (Fin.append _ _)) (letters (initial (Fin.append _ _))*edges (initial (Fin.append _ _)))⁻¹=x.fst.boundary
      simp only [initial_append,l,inv_inv,Fin.snoc_init_self]
  · apply Data.ext
    · change cpH (edges (initial (Fin.append _ _)))⁻¹ (terminal (Fin.append _ _))=x.snd.handle
      simp only [initial_append,terminal_append]
      exact funext (fun i=>cp_inv _ _)
    · change Fin.snoc (terminal (Fin.append _ _)) (letters (initial (Fin.append _ _))*edges (initial (Fin.append _ _)))=x.snd.boundary
      simp only [initial_append,terminal_append,l,←r,Fin.snoc_init_self]

def joining : Join g h b c G ≃ Data (g+h) (b+c) G := ⟨combine,split,split_combine,combine_split⟩
#print axioms joining
end WellNestedWordProblem.SurfaceGraph
