import WNSurfaceGraphCoverOccurrences
import WNSurfaceGraphFreePiece
namespace WellNestedWordProblem.SurfaceGraph.Rim
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {g b:ℕ}

abbrev Inner (g b:ℕ) := (Fin g × Fin 4) ⊕ Fin b
abbrev Faces (b:ℕ) := Fin b ⊕ Unit
def sector : Fin 4 ≃ Bool×Bool where
  toFun := ![(false,true),(true,true),(false,false),(true,false)]
  invFun
    | (false,true) => 0
    | (true,true) => 1
    | (false,false) => 2
    | (true,false) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨b,s⟩; cases b <;> cases s <;> rfl

def handleLetter (i:Fin g) (k:Fin 4) : Lit (WellNestedWordProblem.SurfaceGraph.Name g b) :=
  (.inl (if (sector k).1 then .inr i else .inl i),(sector k).2)

def allLetters : (Fin b ⊕ Inner g b) ≃ Lit (WellNestedWordProblem.SurfaceGraph.Name g b) where
  toFun
    | .inl j => (.inr j,false)
    | .inr (.inl (i,k)) => handleLetter i k
    | .inr (.inr j) => (.inr j,true)
  invFun
    | (.inl (.inl i),s) => .inr (.inl (i,sector.symm (false,s)))
    | (.inl (.inr i),s) => .inr (.inl (i,sector.symm (true,s)))
    | (.inr j,true) => .inr (.inr j)
    | (.inr j,false) => .inl j
  left_inv := by
    rintro (j|⟨i,k⟩|j)
    · rfl
    · fin_cases k <;> rfl
    · rfl
  right_inv := by rintro ⟨(i|i)|j,s⟩ <;> cases s <;> rfl

def loc : Inner g b ≃ Fin (g*4+b) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
def innerLetter (i:Fin (g*4+b)) : Lit (WellNestedWordProblem.SurfaceGraph.Name g b) := allLetters (.inr (loc.symm i))
def words : Faces b→Word (WellNestedWordProblem.SurfaceGraph.Name g b)
  | .inl j => [(.inr j,false)]
  | .inr _ => List.ofFn innerLetter

def first (j:Fin b) : Fin (words (g:=g) (.inl j)).length := ⟨0,by simp [words]⟩
theorem first_eq (j:Fin b) (i:Fin (words (g:=g) (.inl j)).length) : i=first j := by
  apply Fin.ext; have small := i.isLt; change i.val<1 at small; change i.val=0; omega

noncomputable def occ : Occ (words (g:=g) (b:=b)) ≃ (Fin b ⊕ Inner g b) where
  toFun
    | ⟨.inl j,_⟩ => .inl j
    | ⟨.inr _,k⟩ => .inr (loc.symm (Fin.cast (by simp [words]) k))
  invFun
    | .inl j => ⟨.inl j,first j⟩
    | .inr s => ⟨.inr (),Fin.cast (by simp [words]) (loc s)⟩
  left_inv := by
    rintro ⟨j|u,k⟩
    · cases first_eq j k; rfl
    · cases u; simp
  right_inv := by
    rintro (j|s)
    · rfl
    · simp

theorem complete : Function.Bijective (letterAt (words (g:=g) (b:=b))) := by
  let e := (occ (g:=g) (b:=b)).trans allLetters
  have eq : letterAt (words (g:=g) (b:=b))=(e : _→_) := by
    funext p; rcases p with ⟨j|u,i⟩
    · rw [first_eq j i]; rfl
    · cases u
      change Fin (List.ofFn (innerLetter (g:=g) (b:=b))).length at i
      change (List.ofFn innerLetter).get i=allLetters (.inr (loc.symm (Fin.cast _ i)))
      simp [List.get_eq_getElem,innerLetter]; rfl
  rw [eq]; exact e.bijective

#print axioms complete
end WellNestedWordProblem.SurfaceGraph.Rim
