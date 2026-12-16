import WNSurfaceGraphCoverOccurrences
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceGraph.Schreier
variable {I J L:Type} [Group L]

def inverted (w:Word I) := w.reverse.map flip
theorem inverted_value (f:I→L) (w:Word I) : value f (inverted w)=(value f w)⁻¹ := by
  induction w with
  | nil=>simp [inverted]
  | cons a w ih=>
    change value f ((a::w).reverse.map flip)=_
    rw [List.reverse_cons,List.map_append,val_append]
    change value f (inverted w)*value f [flip a]=_
    simp [ih]

def oriented (plus:Bool) (w:Word I) := if plus then w else inverted w

def revOccurrence (W:J→Word I) : Occ (fun j=>inverted (W j)) ≃ Occ W where
  toFun
    | ⟨j,i⟩=>⟨j,(Fin.cast (by simp [inverted]) i).rev⟩
  invFun
    | ⟨j,i⟩=>⟨j,Fin.cast (by simp [inverted]) i.rev⟩
  left_inv := by rintro ⟨j,i⟩; simp
  right_inv := by rintro ⟨j,i⟩; simp

def reverseLit : Lit I ≃ Lit I := ⟨flip,flip,flip_twice,flip_twice⟩
theorem inverted_once (W:J→Word I) (h:Function.Bijective (letterAt W)) : Function.Bijective (letterAt (fun j=>inverted (W j))) := by
  let e:Occ (fun j=>inverted (W j))≃Lit I := (revOccurrence W).trans ((Equiv.ofBijective _ h).trans reverseLit)
  have eq : letterAt (fun j=>inverted (W j))=(e : _→_) := by
    funext p; obtain ⟨j,i⟩:=p
    change Fin ((W j).reverse.map flip).length at i
    change ((W j).reverse.map flip).get i=flip ((W j).get _)
    simp [List.get_eq_getElem,List.getElem_reverse,Fin.rev,revOccurrence]
    congr 2 <;> omega
  rw [eq]; exact e.bijective

theorem oriented_once (b:Bool) (W:J→Word I) (h:Function.Bijective (letterAt W)) :
    Function.Bijective (letterAt (fun j=>oriented b (W j))) := by
  cases b
  · exact inverted_once _ h
  · exact h

end WellNestedWordProblem.SurfaceGraph.Polygon
