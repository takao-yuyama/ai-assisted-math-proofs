import HeadFrames
import CheckedPathLanguages

/-! The restricted graph has actual commensurator weights. A missing list
index is isolated and uses the trivial subgroup as its model. -/

namespace TreeAdjoiningLanguages.HeadCFGGeometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets TreeAdjoiningLanguages.CosetAtlas TreeAdjoiningLanguages.FiniteCosetTable MullerSchupp.CheckedPathLanguages MullerSchupp.HeadSimulation
open MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.HeadFrames

variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

private noncomputable def representative (s : State G) : Block G × G := Classical.choose (Quotient.exists_rep s)
private theorem rep_spec (s : State G) : tag (representative s).1 (representative s).2 = s :=
  Classical.choose_spec (Quotient.exists_rep s)

private theorem rep_edge {s t : State G} {a : G} (edge : move s a = t) :
    (representative s).1 = (representative t).1 ∧
    E (model (representative s).1).val ((representative s).2 ⋆ a ⋆ ι (representative t).2) := by
  apply tag_eq.mp
  rw [← move_tag, rep_spec, rep_spec]
  exact edge

private theorem lookup_index {S : Type} {xs : List S} {p : S} (member : p ∈ xs) :
    xs[(index xs p).val]? = some p := by
  classical
  change xs[xs.idxOf p]? = some p
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem member), List.getElem_idxOf]

private noncomputable def indexBlock (xs : List (State G)) (i : Fin (xs.length+1)) : Option (Block G) :=
  xs[i.val]?.map (fun s => (representative s).1)

private noncomputable def indexRep (xs : List (State G)) (i : Fin (xs.length+1)) : G :=
  (xs[i.val]?.map (fun s => (representative s).2)).getD 𝟙

private def trivialSubgroup (G : Type) [GroupLaw G] : Subgroup G where
  mem x := x = 𝟙
  one := rfl
  mul := by rintro _ _ rfl rfl; simp
  inv := by rintro _ rfl; simpa using GroupLaw.inv_mul (𝟙 : G)

private theorem trivial_local : LocallyVC (trivialSubgroup G) := by
  intro xs inside
  refine ⟨𝟙, .one, [𝟙], ?_, ?_⟩
  · intro x hx
    have := List.mem_singleton.mp hx
    exact this ▸ .one
  · intro x hx
    have eq : x = 𝟙 := by
      induction hx with
      | one => rfl
      | letter h => exact inside _ h
      | mul _ _ h k => simp [h,k]
      | inv _ h => rw [h]; simpa using GroupLaw.inv_mul (𝟙 : G)
    exact ⟨𝟙,by simp,0,Or.inl (by simp [MullerSchupp.ParentCosets.pow,eq])⟩

private noncomputable def groupAt : Option (Block G) → Subgroup G
  | none => trivialSubgroup G
  | some b => commensurator (model b).val

noncomputable def geometry {A : Type} (xs : List (State G)) (atoms : List G) (v : A → G)
    (small : ∀ (a : Axis G), LocallyVC (commensurator a.val)) :
    Geometry (restricted xs atoms move) v (Option (Block G)) where
  block := indexBlock xs
  rep := indexRep xs
  subgroup := groupAt
  localVC := by intro b; cases b with | none => exact trivial_local | some b => exact small _
  edgeBlock := by
    rintro i a j ⟨p,hp,q,hq,rfl,rfl,_,edge⟩
    simp only [indexBlock,lookup_index hp,lookup_index hq,Option.map_some]
    exact congrArg some (rep_edge edge).1
  edgeWeight := by
    rintro i a j ⟨p,hp,q,hq,rfl,rfl,_,edge⟩
    simpa only [indexBlock,indexRep,lookup_index hp,lookup_index hq,Option.map_some,
      Option.getD_some,groupAt,commensurator] using (rep_edge edge).2

end TreeAdjoiningLanguages.HeadCFGGeometry
