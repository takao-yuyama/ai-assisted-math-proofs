import WNGraphPairSparseWords
import WNGraphPairPeripheralHNN
namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid WellNestedWordProblem.GraphPair.PeripheralHNN
variable {E:Type} [DecidableEq E]

def offPivot (a:E) (b:E) := decide (b≠a)
abbrev Remaining (a:E):=FreeGroup (Side (offPivot a) true)

instance pivotUnique (a:E) : Unique (Side (offPivot a) false) where
  default:=⟨a,by simp [offPivot]⟩
  uniq z:=Subtype.ext (by simpa [offPivot] using z.property)

noncomputable def pivotFactor (a:E) : FreeGroup E≃*Whole (Remaining a) :=
  (decomposition (offPivot a)).trans ((MulEquiv.refl _).coprodCongr FreeGroup.mulEquivIntOfUnique)

theorem absent_base (a:Direction E) (w:List (Direction E)) (silent:avoids a w) :
    ∃b:Remaining a.1,pivotFactor a.1 (eval w)=Coprod.inl b := by
  obtain ⟨b,h⟩:=side_mem (offPivot a.1) true w (fun d hd=>by simp [offPivot,silent d hd])
  refine ⟨b,?_⟩
  change Coprod.map (MonoidHom.id _) FreeGroup.mulEquivIntOfUnique.toMonoidHom ((decomposition _) (eval w))=_
  rw [←h]; simp

theorem pivot_gen (a:E) : pivotFactor a (FreeGroup.of a)=stable (Remaining a) := by
  let z:Side (offPivot a) false:=⟨a,by simp [offPivot]⟩
  have split:decomposition (offPivot a) (FreeGroup.of a)=Coprod.inr (FreeGroup.of z) := by
    simp [decomposition,separate,offPivot,z]
  change Coprod.map (MonoidHom.id _) FreeGroup.mulEquivIntOfUnique.toMonoidHom ((decomposition _) _)=_
  rw [split]
  simp [FreeGroup.mulEquivIntOfUnique,FreeGroup.equivIntOfUnique,stable]

def signedStable (B:Type) [Group B] (s:Bool) : Whole B := if s then stable B else (stable B)⁻¹

theorem pivot_letter (a:E) (d:Direction E) (same:d.1=a) :
    pivotFactor a (letter d)=signedStable (Remaining a) d.2 := by
  obtain ⟨e,s⟩:=d
  change e=a at same
  subst e
  cases s <;> simp [letter,signedStable,pivot_gen]

/-- Normal form of each row at a generator with at most two
occurrences. The remaining syllables are actual elements of the
complementary free factor, and the conjugator is unrestricted. -/
theorem sparse_factor (a:Direction E) (w:List (Direction E)) (small:multiplicity a w≤2) :
    let A:=Remaining a.1
    let z:=pivotFactor a.1 (eval w)
    z∈Coprod.inl.range ∨ (∃g:Whole A,∃s:Bool,∃b:A,g⁻¹*z*g=signedStable A s*Coprod.inl b) ∨
      ∃g:Whole A,∃s t:Bool,∃b c:A,g⁻¹*z*g=signedStable A s*Coprod.inl b*signedStable A t*Coprod.inl c := by
  let φ:=pivotFactor a.1
  rcases cyclic_sparse a w small with plain|⟨d,u,hd,silent,g,eq⟩|⟨d,e,u,v,hd,he,hu,hv,g,eq⟩
  · obtain ⟨b,h⟩:=absent_base a w plain; exact Or.inl ⟨b,h.symm⟩
  · obtain ⟨b,h⟩:=absent_base a u silent
    refine Or.inr (Or.inl ⟨φ g,d.2,b,?_⟩)
    have tr:=congrArg (pivotFactor a.1) eq
    simpa [map_mul,map_inv,pivot_letter a.1 d hd,h] using tr
  · obtain ⟨b,hb⟩:=absent_base a u hu
    obtain ⟨c,hc⟩:=absent_base a v hv
    refine Or.inr (Or.inr ⟨φ g,d.2,e.2,b,c,?_⟩)
    have tr:=congrArg (pivotFactor a.1) eq
    simpa [map_mul,map_inv,pivot_letter a.1 d hd,pivot_letter a.1 e he,hb,hc] using tr

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.sparse_factor
