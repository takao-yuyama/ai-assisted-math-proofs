import WNSurfaceGraphRimAlphabet
namespace WellNestedWordProblem.SurfaceGraph.Rim
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceOrientation
variable {g b:ℕ} {L:Type} [Group L]

def block (s:Fin (g*4)) : Lit (WellNestedWordProblem.SurfaceGraph.Name g b) :=
  let z:=finProdFinEquiv.symm s; handleLetter z.1 z.2

theorem split_inner : innerLetter (g:=g) (b:=b)=Fin.append block (fun j=>(Sum.inr j,true)) := by
  funext t; refine Fin.addCases ?_ ?_ t
  · intro s; simp [innerLetter,loc,block,allLetters,Fin.append_left]
  · intro j; simp [innerLetter,loc,allLetters,Fin.append_right]

theorem handle_blocks : List.ofFn (block (g:=g) (b:=b)) =
    (List.ofFn fun i:Fin g=>List.ofFn (handleLetter (b:=b) i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have eq : (⟨i.val*4+j.val,by nlinarith [i.isLt,j.isLt]⟩ : Fin (g*4))=finProdFinEquiv (i,j) := by
    apply Fin.ext; change i.val*4+j.val=j.val+4*i.val; omega
  simp [block,eq]

theorem block_value (f:WellNestedWordProblem.SurfaceGraph.Name g b→L) (i:Fin g) :
    value f (List.ofFn (handleLetter i))=cross (f (.inl (.inl i))) (f (.inl (.inr i))) := by
  simp [List.ofFn_succ,handleLetter,sector,value,lit,signed,cross,mul_assoc]

theorem collect (f:X→L) (ls:List (Word X)) : value f ls.flatten=(ls.map (value f)).prod := by
  induction ls with | nil=>rfl | cons a l ih=>simp [ih]

theorem big_value (f:WellNestedWordProblem.SurfaceGraph.Name g b→L) :
    value f (words (.inr ()))=surfaceRel f := by
  change value f (List.ofFn innerLetter)=_
  rw [split_inner,List.ofFn_fin_append,val_append,handle_blocks,collect]
  simp only [List.map_ofFn,Function.comp_def,block_value]
  simp [List.map_ofFn,surfaceRel,letters,edges,clashes,pairs,rimGen,value,lit,signed,Function.comp_def]

def index : Faces b ≃ Fin (b+1) := (Equiv.sumCongr (Equiv.refl _) (finOneEquiv.symm)).trans finSumFinEquiv

theorem peripheral (j:Faces b) : value FreeGroup.of (words (g:=g) j)=((freeBasis g b).boundary (index j))⁻¹ := by
  rcases j with i|u
  · have first : index (b:=b) (.inl i)=i.castSucc := Fin.ext rfl
    rw [first]; simp [words,freeBasis,leaveOne,lit,signed,rimGen]
  · cases u
    rw [big_value]
    have last : index (b:=b) (.inr ())=Fin.last b := Fin.ext (by simp [index])
    rw [last]; simp [freeBasis,leaveOne,surfaceRel]

#print axioms peripheral
end WellNestedWordProblem.SurfaceGraph.Rim
