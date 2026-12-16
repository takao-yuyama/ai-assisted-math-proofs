import WNGraphPairFreeSplitting
import WNGraphPairRoseCatalog
import Mathlib.Logic.Equiv.Fin.Rotate

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

abbrev Tag (w:Multiword I E) := Σi:I,Fin (w i).length
def cyclicNext (w:Multiword I E) : Equiv.Perm (Tag w) := Equiv.sigmaCongrRight fun i=>finRotate (w i).length
def cyclicDir (w:Multiword I E) (t:Tag w) := (w t.1).get t.2

private theorem chain_get (first p:Direction E) (l:List (Direction E)) (n:ℕ) (h:n<l.length+1) :
    (chain first p l)[n]? = some (opposite ((p::l)[n]'(by simpa using h)),
      (l++[first])[n]'(by simp;omega)) := by
  induction l generalizing p n with
  | nil =>
    obtain rfl:n=0 := by simpa using h
    rfl
  | cons d ds ih =>
    cases n with
    | zero => rfl
    | succ j => simpa only [chain,List.getElem?_cons_succ,List.getElem_cons_succ,List.cons_append] using ih d j (by simpa using h)

private theorem rotated_entry (first:Direction E) (ds:List (Direction E)) (k:Fin (first::ds).length) :
    (first::ds).get (finRotate _ k)=(ds++[first])[k.val]'(by have:=k.isLt; simp_all) := by
  change (first::ds)[(finRotate (ds.length+1) k).val]=_
  by_cases h:k=Fin.last ds.length
  · subst k; simp
  · have small : k.val<ds.length := Fin.val_lt_last h
    simp only [coe_finRotate,if_neg h,List.getElem_cons_succ,List.getElem_append_left small]

theorem turn_positions (w:Multiword I E) (z:Turn E) :
    (∃i,z∈ring (w i)) ↔ ∃t:Tag w,(opposite (cyclicDir w t),cyclicDir w (cyclicNext w t))=z := by
  have row (v:List (Direction E)) : z∈ring v ↔ ∃k:Fin v.length,(opposite (v.get k),v.get (finRotate _ k))=z := by
    cases v with
    | nil => simp [ring]
    | cons d ds =>
      constructor
      · intro mem
        have length (p:Direction E) (l:List (Direction E)) : (chain d p l).length=l.length+1 := by
          induction l generalizing p with
          | nil => rfl
          | cons h t ih => simp [chain,ih]
        obtain ⟨k,hk⟩:=List.mem_iff_get.mp mem
        have bound:k.val<ds.length+1 := by simpa only [ring,length] using k.isLt
        let j:Fin (d::ds).length:=⟨k.val,bound⟩
        have e := chain_get d d ds k.val bound
        have got : (chain d d ds)[k.val]?=some z := by
          rw [List.getElem?_eq_getElem (by simpa only [length] using bound)]
          exact congrArg some hk
        refine ⟨j,?_⟩
        rw [rotated_entry]
        exact Option.some.inj (e.symm.trans got)
      · rintro ⟨k,rfl⟩
        rw [rotated_entry]
        exact List.mem_of_getElem? (chain_get d d ds k.val k.isLt)
  constructor
  · rintro ⟨i,mem⟩
    obtain ⟨k,hk⟩:=(row _).mp mem
    exact ⟨⟨i,k⟩,hk⟩
  · rintro ⟨⟨i,k⟩,h⟩
    exact ⟨i,(row _).mpr ⟨k,h⟩⟩

/-- The actual labelled turn of a finite multicycle has the incoming
and outgoing directions used by the finite piece catalogue. -/
theorem tag_flags (w:Multiword I E) (z:Turn E) :
    (∃i,z∈ring (w i)) ↔ ∃t:Tag w,
      (turnGerm (cyclicNext w) (cyclicDir w) (t,false),turnGerm (cyclicNext w) (cyclicDir w) (t,true))=z := by
  rw [turn_positions]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨cyclicNext w t,by simp [turnGerm]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(cyclicNext w).symm t,by simp [turnGerm]⟩

/-- Each indexed turn, including a repeated turn with the same two labels,
corresponds to a unique position of the cyclic word. -/
theorem cyclic_turn_indices (v:List (Direction E)):
    ∃e:Fin (ring v).length≃Fin v.length,∀k,(ring v).get k=
      (opposite (v.get (e k)),v.get (finRotate _ (e k))) := by
  cases v with
  | nil=>exact ⟨Equiv.refl _,fun k=>Fin.elim0 k⟩
  | cons d ds=>
    have size (p:Direction E) (l:List (Direction E)):(chain d p l).length=l.length+1:=by
      induction l generalizing p with
      | nil=>rfl
      | cons h t ih=>simp [chain,ih]
    have eq:(ring (d::ds)).length=(d::ds).length:=size d ds
    refine ⟨finCongr eq,?_⟩
    intro k
    let j:Fin (d::ds).length:=finCongr eq k
    change (ring (d::ds)).get k=(opposite ((d::ds).get j),(d::ds).get (finRotate _ j))
    rw [rotated_entry]
    have bound:k.val<ds.length+1:=by simpa only [ring,size] using k.isLt
    exact Option.some.inj ((List.getElem?_eq_getElem k.isLt).symm.trans (chain_get d d ds k.val bound))

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.tag_flags
