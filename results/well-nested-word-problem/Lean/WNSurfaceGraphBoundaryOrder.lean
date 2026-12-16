import WNSurfaceGraphJoin
import WNSurfaceGraphModels
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
variable {G H:Type} [Group G] [Group H]

/-- Move the specified boundary past the following `r` boundaries.
Only its representative changes, by conjugacy. -/
def slide (l r:ℕ) (u:Boundaries (l+(r+1)) G) : Boundaries (l+r+1) G :=
  let rest := Fin.tail (terminal u : Fin (r+1)→G)
  let x := (terminal u : Fin (r+1)→G) 0
  Fin.snoc (Fin.append (initial u : Fin l→G) rest) (conj (edges rest)⁻¹ x)

def unslide (l r:ℕ) (u:Boundaries (l+r+1) G) : Boundaries (l+(r+1)) G :=
  let v := Fin.init u
  let rest : Fin r→G := terminal v
  Fin.append (initial v : Fin l→G) (Fin.cons (conj (edges rest) (u (Fin.last _))) rest)

theorem slide_back (l r:ℕ) (u:Boundaries (l+(r+1)) G) : unslide l r (slide l r u)=u := by
  simp only [slide,unslide,Fin.init_snoc,Fin.snoc_last,initial_append,terminal_append]
  have cancel (s x:G) : conj s (conj s⁻¹ x)=x := by simp [conj,mul_assoc]
  rw [cancel,Fin.cons_self_tail,halves]

theorem back_slide (l r:ℕ) (u:Boundaries (l+r+1) G) : slide l r (unslide l r u)=u := by
  simp only [slide,unslide,initial_append,terminal_append,Fin.tail_cons,Fin.cons_zero]
  have cancel (s x:G) : conj s⁻¹ (conj s x)=x := by simp [conj,mul_assoc]
  rw [cancel,halves,Fin.snoc_init_self]

theorem slide_value (l r:ℕ) (u:Boundaries (l+(r+1)) G) : edges (slide l r u)=edges u := by
  let v : Fin (r+1)→G := terminal u
  have vprod : edges v=v 0*edges (Fin.tail v) := by rw [edges,List.ofFn_succ]; rfl
  calc edges (slide l r u) = edges (initial u : Fin l→G)*(v 0*edges (Fin.tail v)) := by
         rw [slide,edges_snoc,edges_append]; simp [v,conj,mul_assoc]
       _ = edges u := by rw [←vprod,←edges_append]; exact congrArg edges (halves u)

def reindex (l r s:ℕ) (u:Boundaries ((l+(r+1))+s) G) : Boundaries ((l+r+1)+s) G :=
  Fin.append (slide l r (initial u)) (terminal u)
def undoIndex (l r s:ℕ) (u:Boundaries ((l+r+1)+s) G) : Boundaries ((l+(r+1))+s) G :=
  Fin.append (unslide l r (initial u)) (terminal u)

theorem reindex_value (l r s:ℕ) (u:Boundaries ((l+(r+1))+s) G) : edges (reindex l r s u)=edges u := by
  rw [reindex,edges_append,slide_value,←edges_append,halves]

def reordered (l r s:ℕ) : Data g ((l+(r+1))+s) G ≃ Data g ((l+r+1)+s) G where
  toFun x := ⟨x.handle,reindex l r s x.boundary,by rw [reindex_value]; exact x.rel⟩
  invFun x := ⟨x.handle,undoIndex l r s x.boundary,by
    rw [←reindex_value l r s,undoIndex,reindex,initial_append,terminal_append,back_slide,halves]; exact x.rel⟩
  left_inv x := Data.ext rfl (by simp only [reindex,undoIndex,initial_append,terminal_append,slide_back,halves])
  right_inv x := Data.ext rfl (by simp only [reindex,undoIndex,initial_append,terminal_append,back_slide,halves])

private theorem post_append {α β:Type} (f:α→β) (u:Fin n→α) (v:Fin m→α) :
    f∘Fin.append u v=Fin.append (f∘u) (f∘v) := by
  funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem slide_map (f:G→*H) (l r:ℕ) (u:Boundaries (l+(r+1)) G) : slide l r (f∘u)=f∘slide l r u := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [slide,Fin.snoc_last,Function.comp_apply]
    change conj (edges (f∘Fin.tail (terminal u : Fin (r+1)→G)))⁻¹ (f _) = f (conj _ _)
    rw [←map_edges]; simp [conj,terminal]
  · intro j
    simp only [slide,Fin.snoc_castSucc,Function.comp_apply]
    exact (congrFun (post_append f (initial u : Fin l→G) (Fin.tail (terminal u : Fin (r+1)→G))) j).symm

noncomputable def reorderModel (l r s:ℕ) {A:Type} [Group A] (m:Model A g ((l+(r+1))+s)) : Model A g ((l+r+1)+s) where
  param := m.param.trans (reordered l r s)
  natural f k := by
    change reordered l r s (m.param (k.comp f))=_
    rw [m.natural]; apply Data.ext
    · rfl
    change Fin.append (slide l r (k∘initial (m.param f).boundary)) _=k∘Fin.append _ _
    rw [slide_map,post_append]; rfl

#print axioms reorderModel
end WellNestedWordProblem.SurfaceGraph
