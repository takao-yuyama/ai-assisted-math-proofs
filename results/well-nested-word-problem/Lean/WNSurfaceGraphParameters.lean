import WNSurfaceOrientationPresentation
import Mathlib.Data.List.OfFn
/-! Standard presentations for orientable surfaces with marked boundaries. -/
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
variable {G H:Type} [Group G] [Group H]

abbrev Handles (g:ℕ) (G:Type) := Fin g→G×G
abbrev Boundaries (b:ℕ) (G:Type) := Fin b→G
def letters (x:Handles g G) := clashes (List.ofFn x)
def edges (u:Boundaries b G) := (List.ofFn u).prod

structure Data (g b:ℕ) (G:Type) [Group G] where
  handle : Handles g G
  boundary : Boundaries b G
  rel : letters handle*edges boundary=1

def cp (z:G) (p:G×G) : G×G := (conj z p.1,conj z p.2)
def cpH (z:G) (x:Handles g G) : Handles g G := cp z ∘ x

theorem cp_inv (z:G) (p:G×G) : cp z⁻¹ (cp z p)=p := by rcases p with ⟨a,b⟩; simp [cp,conj,mul_assoc]
theorem cp_back (z:G) (p:G×G) : cp z (cp z⁻¹ p)=p := by simpa using cp_inv z⁻¹ p

theorem cp_letters (z:G) (x:Handles g G) : letters (cpH z x)=conj z (letters x) := by
  let f := (MulAut.conj z).toMonoidHom
  have cx (a b:G) : cross (conj z a) (conj z b)=f (cross a b) := by
    change _=conj z (cross a b)
    unfold cross conj; group
  change ((List.ofFn (cpH z x)).map (fun p=>cross p.1 p.2)).prod=f _
  unfold letters clashes
  rw [map_list_prod]
  simp only [List.map_ofFn,Function.comp_def,cpH,cp,cx]

theorem letters_append (x:Handles g G) (y:Handles h G) :
    letters (Fin.append x y)=letters x*letters y := by
  simp [letters,clashes,List.ofFn_fin_append]
theorem edges_append (u:Boundaries b G) (v:Boundaries c G) :
    edges (Fin.append u v)=edges u*edges v := by simp [edges,List.ofFn_fin_append]
theorem edges_snoc (u:Boundaries b G) (z:G) : edges (Fin.snoc u z)=edges u*z := by
  unfold edges; rw [List.ofFn_succ' (Fin.snoc u z)]; simp [List.concat_eq_append]
theorem letters_snoc (x:Handles g G) (z:G×G) : letters (Fin.snoc x z)=letters x*cross z.1 z.2 := by
  unfold letters clashes; rw [List.ofFn_succ' (Fin.snoc x z)]; simp [List.concat_eq_append]
theorem edges_init (u:Boundaries (b+1) G) : edges u=edges (Fin.init u)*u (Fin.last b) := by
  simpa only [Fin.snoc_init_self] using edges_snoc (Fin.init u) (u (Fin.last b))
theorem letters_init (x:Handles (g+1) G) : letters x=letters (Fin.init x)*cross (x (Fin.last g)).1 (x (Fin.last g)).2 := by
  simpa only [Fin.snoc_init_self] using letters_snoc (Fin.init x) (x (Fin.last g))

@[ext] theorem Data.ext {p q:Data g b G} (h:p.handle=q.handle) (u:p.boundary=q.boundary) : p=q := by cases p; cases q; simp_all

end WellNestedWordProblem.SurfaceGraph
