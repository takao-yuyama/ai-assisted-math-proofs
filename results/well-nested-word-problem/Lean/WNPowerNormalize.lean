import WNPlaneCyclicRows

/-! Every one-parameter product of powers admits a reduced list on a
subsequence of positive multiples. The identity holds at every multiple,
including zero, and does not require the big powers theorem. -/
namespace WellNestedWordProblem.PowerNormalize
open WNPlane WNPlane.ShortCoset WellNestedWordProblem.PowerRays
open MullerSchupp.ParentCosets (Related InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {G : Type} [Group G]

private theorem product_scale (xs : List G) (k t : ℕ) :
    ((xs.map (·^k)).map (·^t)).prod=(xs.map (·^(k*t))).prod := by
  simp only [List.map_map,Function.comp_def,←pow_mul]

private theorem shorten (w : List G) (bad : ¬(separated w ∧ ∀ a∈w,InfiniteOrder a)) :
    ∃ (k : ℕ) (v : List G), 0<k ∧ v.length<w.length ∧ ∀t, pure w (k*t)=pure v t := by
  classical
  by_cases live : ∀ a∈w,InfiniteOrder a
  · have broken : ¬(w.IsChain (fun a b => ¬Related a b)) := fun h => bad ⟨(sep_chain _).mpr h,live⟩
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at broken
    push Not at broken
    obtain ⟨a,b,l,r,split,related⟩ := broken
    obtain ⟨k,hk,c,_,h⟩ := merge b a (live b (by rw [split]; simp)) (MullerSchupp.ParentCosets.related_symm related)
    refine ⟨k,(l.map (·^k))++c::(r.map (·^k)),hk,by simp [split],?_⟩
    intro t
    simp only [split,pure_product,List.map_append,List.prod_append,List.map_cons,List.prod_cons,product_scale]
    rw [←mul_assoc (a^_) (b^_),h]
  · push Not at live
    obtain ⟨a,mem,fail⟩ := live
    unfold InfiniteOrder at fail
    push Not at fail
    obtain ⟨k,hk,unit⟩ := fail
    rw [natPow_project] at unit
    change a^k=(1:G) at unit
    obtain ⟨l,r,split⟩ := List.append_of_mem mem
    refine ⟨k,(l++r).map (·^k),hk,by simp [split],?_⟩
    intro t
    simp only [split,pure_product,product_scale,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    rw [pow_mul,unit,one_pow,one_mul]

theorem normalize (w : List G) :
    ∃ (d : ℕ) (v : List G), 0<d ∧ separated v ∧ (∀ a∈v,InfiniteOrder a) ∧ ∀ t,pure w (d*t)=pure v t := by
  classical
  by_cases good : separated w ∧ ∀ a∈w,InfiniteOrder a
  · exact ⟨1,w,by decide,good.1,good.2,by simp⟩
  · obtain ⟨k,v,hk,lt,eq⟩ := shorten w good
    obtain ⟨d,u,hd,sep,live,val⟩ := normalize v
    exact ⟨k*d,u,Nat.mul_pos hk hd,sep,live,fun t => by rw [Nat.mul_assoc,eq,val]⟩
termination_by w.length

#print axioms normalize
end WellNestedWordProblem.PowerNormalize
