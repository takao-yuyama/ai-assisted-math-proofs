import WellNestedWordProblem.CubicalGeometry.IteratedLinks
namespace WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph
variable {G:Type} [Group G] {A B:ActionGraph G}

structure Coordinates (A B:ActionGraph G) where
  word:A.V→List B.V
  injective:Function.Injective word
  length:ℕ
  lengths:∀a,(word a).length=length
  positive:0<length
  moves:∀g:G,∀a,word (g•a)=(word a).map (g•·)
  complete:∀a b,a=b ∨ A.graph.Adj a b → ∀x∈word a,∀y∈word b,x≠y → B.graph.Adj x y

def Coordinates.base (A:ActionGraph G):Coordinates A A where
  word x:=[x]
  injective:=by intro a b h; simpa using h
  length:=1
  lengths _:=rfl
  positive:=by decide
  moves _ _:=rfl
  complete:=by
    intro a b same x hx y hy ne
    obtain rfl:x=a:=by simpa using hx
    obtain rfl:y=b:=by simpa using hy
    exact same.resolve_left ne

def Coordinates.extend (t:Coordinates A B):Coordinates A.links B where
  word a:=t.word a.val.1++t.word a.val.2
  injective:=by
    intro a b eq
    obtain ⟨one,two⟩:=List.append_inj eq ((t.lengths a.val.1).trans (t.lengths b.val.1).symm)
    exact Subtype.ext (Prod.ext (t.injective one) (t.injective two))
  length:=t.length+t.length
  lengths:=by simp [t.lengths]
  positive:=by have h:=t.positive; omega
  moves:=by intro g a; change t.word (g•a.val.1)++t.word (g•a.val.2)=_; simp [t.moves]
  complete:=by
    intro a b near x hx y hy ne
    have stem:a.val.1=b.val.1 := near.elim (fun eq=>congrArg (fun p:A.Arrow=>p.val.1) eq) And.left
    have tip:a.val.2=b.val.2 ∨ A.graph.Adj a.val.2 b.val.2 :=
      near.elim (fun eq=>Or.inl (congrArg (fun p:A.Arrow=>p.val.2) eq)) (fun h=>Or.inr h.2)
    rcases List.mem_append.mp hx with x0|x1 <;> rcases List.mem_append.mp hy with y0|y1
    · exact t.complete _ _ (Or.inl stem) x x0 y y0 ne
    · exact t.complete _ _ (Or.inr (by rw [stem]; exact b.property)) x x0 y y1 ne
    · exact t.complete _ _ (Or.inr (by rw [←stem]; exact a.property.symm)) x x1 y y0 ne
    · exact t.complete _ _ tip x x1 y y1 ne

def Coordinates.iterate {A:ActionGraph G} (t:Coordinates A B) (k:ℕ):Coordinates (A.level k) B :=
  match k with
  | 0=>t
  | n+1=>Coordinates.iterate (A:=A.links) t.extend n

theorem Coordinates.fixed (t:Coordinates A B) (g:G) (a:A.V):
    g•a=a ↔ ∀x∈t.word a,g•x=x := by
  rw [←t.injective.eq_iff,t.moves]
  simpa using (List.map_inj_left (l:=t.word a) (f:=(g•·)) (g:=id))

end WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph
#print axioms WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph.Coordinates.fixed
