import WNSurfaceGraphRimAlphabet
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.SurfaceGraph.Polygon
inductive Side | front | rear deriving DecidableEq
instance instFintypeSide : Fintype Side := ⟨{.front,.rear},fun a=>by cases a <;> simp⟩
def plus : Side→Side→Side
  | .front,s => s
  | .rear,.front=>.rear
  | .rear,.rear=>.front
instance instCommGroupSide : CommGroup Side where
  one:=.front
  mul:=plus
  inv:=id
  mul_assoc a b c:=by cases a <;> cases b <;> cases c <;> rfl
  one_mul _:=rfl
  mul_one a:=by cases a <;> rfl
  inv_mul_cancel a:=by cases a <;> rfl
  mul_comm a b:=by cases a <;> cases b <;> rfl

def twist (q:Side) (b:Bool) := if q=.front then b else !b
theorem twice (q:Side) (b:Bool) : twist q (twist q b)=b := by cases q <;> cases b <;> rfl

abbrev Name (r b:ℕ) := Fin r ⊕ Fin b
abbrev Faces (b:ℕ) := Fin b⊕Unit
def chars (i:Name r b) : Side := match i with | .inl _=>.rear | .inr _=>.front
def orientation (r b:ℕ) := FreeGroup.lift (chars (r:=r) (b:=b))

def cap (i:Fin r) : Word (Name r b) := [(.inl i,true),(.inl i,true)]
def last (r b:ℕ) : Word (Name r b) :=
  (List.ofFn (cap (b:=b) (r:=r))).flatten++List.ofFn (fun j:Fin b=>(.inr j,true))
def rims (r b:ℕ) : Faces b→Word (Name r b)
  | .inl j=>[(.inr j,false)]
  | .inr _=>last r b

theorem last_value {K:Type} [Group K] (f:Name r b→K) :
    value f (last r b)=(List.ofFn (fun i:Fin r=>(f (.inl i))^2)).prod*(List.ofFn (fun j:Fin b=>f (.inr j))).prod := by
  have concat (p:List (Word (Name r b))) : value f p.flatten=(p.map (value f)).prod := by
    induction p with | nil=>rfl | cons a p ih=>simp [ih]
  rw [last,val_append,concat]
  simp [List.map_ofFn,Function.comp_def,cap,value,lit,signed,pow_two]

theorem even (r b:ℕ) (j:Faces b) : orientation r b (value FreeGroup.of (rims r b j))=1 := by
  have map (w:Word (Name r b)) : orientation r b (value FreeGroup.of w)=value chars w := by
    rw [←val_map]; congr 1; funext i; simp [orientation]
  rw [map]
  rcases j with j|u
  · simp [rims,lit,signed,chars]; rfl
  · cases u
    rw [rims,last_value]
    have square:(Side.rear)^2=1 := rfl
    simp [chars,square,show Side.front=1 from rfl]

theorem onto (r b:ℕ) : Function.Surjective (orientation (r+1) b) := by
  intro s; cases s with
  | front=>exact ⟨1,map_one _⟩
  | rear=>exact ⟨FreeGroup.of (.inl 0),by simp [orientation,chars]⟩

end WellNestedWordProblem.SurfaceGraph.Crosscap
