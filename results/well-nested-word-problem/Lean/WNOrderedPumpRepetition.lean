import WNOrderedPumpChain
import Mathlib.Data.Fintype.Pigeonhole

namespace WellNestedWordProblem.OrderedBranch.Pumping
open WellNestedMCFG
open WNPlane.Contexts (State size plug mapWords color colors base base_cap)
variable {T B N:Type}

private theorem repeated {X Y:Type} (l:List X) (f:X→Y) (s:List Y) (incl:∀x∈l,f x∈s)
    (long:s.length<l.length) : ∃i j:Fin l.length,i<j ∧ f l[i]=f l[j] := by
  classical
  let C := s.toFinset
  let g (i:Fin l.length) : C := ⟨f l[i],List.mem_toFinset.mpr (incl _ (List.getElem_mem i.isLt))⟩
  have low : Fintype.card C<Fintype.card (Fin l.length) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (List.toFinset_card_le s).trans_lt long
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g low
  have hit : f l[i]=f l[j] := congrArg Subtype.val eq
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,j,lt,hit⟩
  · exact ⟨j,i,gt,hit.symm⟩

private theorem color_bound {Γ:Grammar T N} [Fintype B] [Fintype N] (f:T→List B)
    {s t:State T N} (below:Below Γ s t) (L:ℕ) (len:(color f t).2.flatten.length≤L) :
    color f s∈colors Γ L := by
  classical
  have measure (u:State T N) : (color f u).2.flatten.length=size (fun x => (f x).length) u.2 := by
    change (mapWords f _).flatten.length=_
    rw [←WNPlane.Contexts.value_one,←size,WNPlane.Contexts.size_map]
    simp only [WNPlane.Contexts.value_one]
  have small : (color f s).2.flatten.length≤L := by
    rw [measure] at len ⊢
    exact (below.mono _).trans len
  apply List.mem_flatMap.mpr
  refine ⟨s.1,by simp,List.mem_map.mpr ⟨(color f s).2,?_,rfl⟩⟩
  apply WNPlane.Contexts.mem_lists
  · simpa [color,mapWords] using below.1.arity.le
  · intro w mem
    exact WNPlane.Contexts.mem_lists _ _ _ ((WNPlane.Contexts.part_length_le _ _ mem).trans small) (by simp)

theorem repetition [Fintype B] [Fintype N] (Γ:Grammar T N) (wn:Γ.WellNested) (f:T→List B)
    (m:T→ℕ) {s:State T N} (der:Γ.Derives s.1 s.2) (L:ℕ) (len:(color f s).2.flatten.length≤L)
    (large:(base Γ m)^((colors (B:=B) Γ L).length+1)<size m s.2) :
    ∃(a:N) (r:Tuple T) (F:Witness Γ a a),Below Γ (a,r) s ∧
      mapWords f (plug F.terms r)=mapWords f r ∧ size m r<size m (plug F.terms r) := by
  let cs := colors (B:=B) Γ L
  obtain ⟨l,length,sub,pairs⟩ := large_chain wn m _ (by unfold base; omega) (base_cap Γ m) der (cs.length+1) large
  obtain ⟨i,j,lt,eq⟩ := repeated l (color f) cs (fun x inL => color_bound f (sub x inL) L len) (by omega)
  have rel := List.pairwise_iff_getElem.mp pairs i.val j.val i.isLt j.isLt lt
  have outer := sub l[j] (List.getElem_mem j.isLt)
  generalize l[i.val]=p at eq rel
  generalize l[j.val]=q at eq rel outer
  rcases p with ⟨a,x⟩
  rcases q with ⟨b,y⟩
  obtain rfl : a=b := congrArg Prod.fst eq
  obtain ⟨⟨_,F,e⟩,sm⟩ := rel
  exact ⟨_,y,F,outer,by rw [e]; exact congrArg Prod.snd eq,by rwa [e]⟩

#print axioms repetition
end WellNestedWordProblem.OrderedBranch.Pumping
