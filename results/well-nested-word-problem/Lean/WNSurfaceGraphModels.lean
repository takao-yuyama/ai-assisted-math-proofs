import WNSurfaceGraphParameters
/-! Natural universal properties of the standard surface presentations. -/
namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
variable {G H K:Type} [Group G] [Group H] [Group K]

theorem map_letters (f:G→*H) (x:Handles g G) : f (letters x)=letters (pairMap f∘x) := by
  simp only [letters,clashes,map_list_prod,List.map_ofFn,Function.comp_def,cross,pairMap,map_mul,map_inv]

theorem map_edges (f:G→*H) (u:Boundaries b G) : f (edges u)=edges (f∘u) := by
  simp [edges,map_list_prod,List.map_ofFn]

def Data.map (f:G→*H) (d:Data g b G) : Data g b H where
  handle := pairMap f∘d.handle
  boundary := f∘d.boundary
  rel := by rw [←map_letters,←map_edges,←map_mul,d.rel,map_one]

theorem Data.map_comp (f:G→*H) (k:H→*K) (d:Data g b G) : d.map (k.comp f)=(d.map f).map k := rfl
theorem Data.map_id (d:Data g b G) : d.map (.id G)=d := by ext <;> rfl

structure Model (A:Type) [Group A] (g b:ℕ) where
  param : ∀{G:Type} [Group G],(A→*G) ≃ Data g b G
  natural : ∀{G H:Type} [Group G] [Group H] (f:A→*G) (k:G→*H),param (k.comp f)=(param f).map k

variable {A B:Type} [Group A] [Group B]
def Model.generators (m:Model A g b) : Data g b A := m.param (.id A)
theorem Model.apply (m:Model A g b) (f:A→*H) : m.param f=m.generators.map f := m.natural (.id A) f

noncomputable def Model.compare (m:Model A g b) (n:Model B g b) : A≃*B := by
  let f : A→*B := m.param.symm n.generators
  let q : B→*A := n.param.symm m.generators
  have l : q.comp f=.id A := by
    apply m.param.injective
    rw [m.natural,show m.param f=n.generators from m.param.apply_symm_apply _,←n.apply,show n.param q=m.generators from n.param.apply_symm_apply _]
    rfl
  have r : f.comp q=.id B := by
    apply n.param.injective
    rw [n.natural,show n.param q=m.generators from n.param.apply_symm_apply _,←m.apply,show m.param f=n.generators from m.param.apply_symm_apply _]
    rfl
  exact ⟨⟨f,q,DFunLike.congr_fun l,DFunLike.congr_fun r⟩,f.map_mul⟩

def closedBasis (g:ℕ) : Data g 0 (SurfaceMCFG.Cayley.Vertex g) where
  handle := fun i=>(SurfaceMCFG.Cayley.standard (.inl i),SurfaceMCFG.Cayley.standard (.inr i))
  boundary := Fin.elim0
  rel := by simpa [edges,letters,standardPairs] using standard_rel g

noncomputable def closedModel (g:ℕ) : Model (SurfaceMCFG.Cayley.Vertex g) g 0 where
  param := {
    toFun := fun f=>(closedBasis g).map f
    invFun := fun d=>orientHom d.handle (by simpa [letters,edges] using d.rel)
    left_inv := fun f=>by
      apply ext_standard
      intro i
      rw [orient_value]
      cases i <;> rfl
    right_inv := fun d=>by
      apply Data.ext
      · funext i
        apply Prod.ext
        · exact orient_value _ _ (.inl i)
        · exact orient_value _ _ (.inr i)
      · funext i; exact i.elim0 }
  natural := fun _ _=>rfl

#print axioms closedModel
end WellNestedWordProblem.SurfaceGraph
