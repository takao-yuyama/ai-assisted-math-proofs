import WNSurfaceGraphBoundaryOrder
namespace WellNestedWordProblem.SurfaceGraph.OpenSurface
open WellNestedWordProblem.SurfaceOrientation
variable {G H:Type} [Group G] [Group H]

def pivot (l r:ℕ):Fin (l+r+1):=⟨l,by omega⟩

theorem survivors (l r:ℕ) (u:Boundaries (l+(r+1)) G) (k:Fin (l+r)):
    slide l r u k.castSucc=u ((pivot l r).succAbove k):=by
  simp only [slide,Fin.snoc_castSucc]
  refine Fin.addCases ?_ ?_ k
  · intro i
    rw [Fin.append_left,Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact i.isLt
  · intro i
    rw [Fin.append_right,Fin.succAbove_of_le_castSucc]
    · apply congrArg u; apply Fin.ext
      change l+(i.val+1)=l+i.val+1
      omega
    · exact Nat.le_add_right _ _

theorem selected (l r:ℕ) (u:Boundaries (l+(r+1)) G):
    ∃t:G,slide l r u (Fin.last (l+r))=t*u (pivot l r)*t⁻¹:=by
  refine ⟨(edges (Fin.tail (terminal u:Fin (r+1)→G)))⁻¹,?_⟩
  rw [slide,Fin.snoc_last];rfl

def slideData (l r:ℕ):Data g (l+(r+1)) G≃Data g (l+r+1) G where
  toFun m:=⟨m.handle,slide l r m.boundary,by rw [slide_value];exact m.rel⟩
  invFun m:=⟨m.handle,unslide l r m.boundary,by rw [←slide_value l r,back_slide];exact m.rel⟩
  left_inv m:=Data.ext rfl (slide_back ..)
  right_inv m:=Data.ext rfl (back_slide ..)

noncomputable def move (l r:ℕ) (m:Model G g (l+(r+1))):Model G g (l+r+1) where
  param:=m.param.trans (slideData l r)
  natural f k:=by
    change slideData l r (m.param (k.comp f))=_
    rw [m.natural]; apply Data.ext
    · rfl
    exact slide_map k l r (m.param f).boundary

structure LastChart (m:Model G g (n+1)) (j:Fin (n+1)) where
  model:Model G g (n+1)
  turn:G
  end_value:model.generators.boundary (Fin.last n)=turn*m.generators.boundary j*turn⁻¹
  remaining:∀k,model.generators.boundary k.castSucc=m.generators.boundary (j.succAbove k)

/-- Specify an arbitrary physical boundary to be glued. All the
unconsumed boundary representatives remain unchanged, in their
previous relative order. -/
theorem mark_last (m:Model G g (n+1)) (j:Fin (n+1)):Nonempty (LastChart m j):=by
  have fit:∃l r:ℕ,l+r=n ∧ j.val=l:=⟨j.val,n-j.val,by have:=j.isLt;omega,rfl⟩
  obtain ⟨l,r,hn,hj⟩:=fit
  subst n
  have same:j=pivot l r:=Fin.ext hj
  subst j
  obtain ⟨t,atEnd⟩:=selected l r m.generators.boundary
  exact ⟨⟨move l r m,t,atEnd,survivors l r m.generators.boundary⟩⟩

#print axioms mark_last
end WellNestedWordProblem.SurfaceGraph.OpenSurface
