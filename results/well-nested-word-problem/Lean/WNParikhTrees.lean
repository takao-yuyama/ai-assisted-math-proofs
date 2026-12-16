import HeadFiniteFibers
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.List
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

/-! In a finite binary derivation, shorten a loop between vertices with
the same root label and the same set of descendant labels. The shortened
tree still contains every attachment label needed to reinsert any of its
removed loops. This gives the semilinear image for commutative weights. -/
namespace WellNestedWordProblem.ParikhTrees
open TreeAdjoiningLanguages.HeadFiniteFibers
variable {N M : Type} [DecidableEq N]

def labels : Tree N → List N
  | .leaf a _ _ => [a]
  | .fork a l r => a :: (labels l ++ labels r)

def support (t : Tree N) : Finset N := (labels t).toFinset

private theorem tag_mem (t : Tree N) : tag t ∈ support t := by
  cases t <;> simp [tag, support, labels]

omit [DecidableEq N] in
private theorem labels_length (t : Tree N) : (labels t).length = nodes t := by
  induction t with
  | leaf => rfl
  | fork n l r lh rh => simp [labels,nodes,mass] at *; omega

omit [DecidableEq N] in
private theorem nodes_height (t : Tree N) : nodes t < 2 ^ height t := by
  induction t with
  | leaf => change 1 < (2:Nat)^1; decide
  | fork n l r lh rh =>
    have ll := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left (height l) (height r))
    have rr := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right (height l) (height r))
    simp only [height,Nat.pow_succ]
    change 1+nodes l+nodes r < _
    omega

def side : List (Frame N) → List N
  | [] => []
  | .left a r :: cs => a :: (labels r ++ side cs)
  | .right a l :: cs => a :: (labels l ++ side cs)

theorem support_fill (cs : List (Frame N)) (t : Tree N) :
    support (fill cs t) = (side cs).toFinset ∪ support t := by
  induction cs with
  | nil => simp [side,fill]
  | cons c cs ih =>
    cases c <;> ext n <;> simp [fill, Frame.put, side, support,labels,
      show ∀x,x∈labels (fill cs t) ↔ x∈side cs ∨ x∈labels t from
        fun x => by simpa [support] using (Finset.ext_iff.mp ih x)]
    all_goals tauto

theorem locate_label (t : Tree N) {x : N} (mem : x ∈ support t) :
    ∃ cs s, t = fill cs s ∧ tag s = x := by
  induction t with
  | leaf a i j =>
    exact ⟨[],_,rfl,by simpa [support,labels,tag,eq_comm] using mem⟩
  | fork a l r lh rh =>
    simp [support,labels] at mem
    rcases mem with e | hl | hr
    · exact ⟨[],_,rfl,e.symm⟩
    · obtain ⟨c,s,e,eq⟩ := lh (by simpa [support] using hl)
      exact ⟨.left a r::c,s,by simp [fill,Frame.put,e],eq⟩
    · obtain ⟨c,s,e,eq⟩ := rh (by simpa [support] using hr)
      exact ⟨.right a l::c,s,by simp [fill,Frame.put,e],eq⟩

private def colors (f : Tree N → C) : List (Frame N) → Tree N → List C
  | [], t => [f t]
  | a :: cs, t => f (fill (a::cs) t) :: colors f cs t

omit [DecidableEq N] in
private theorem colors_length (f : Tree N → C) (cs : List (Frame N)) (t : Tree N) :
    (colors f cs t).length = cs.length+1 := by
  induction cs <;> simp [colors, *]

omit [DecidableEq N] in
private theorem locate_color (f : Tree N → C) (cs : List (Frame N)) (t : Tree N) {z}
    (mem : z ∈ colors f cs t) :
    ∃ a b, cs = a ++ b ∧ f (fill b t) = z := by
  induction cs with
  | nil => exact ⟨[],[],rfl, (List.mem_singleton.mp mem).symm⟩
  | cons c cs ih =>
    rcases List.mem_cons.mp mem with e | h
    · exact ⟨[],_,rfl,e.symm⟩
    · obtain ⟨a,b,e,eq⟩ := ih h
      exact ⟨c::a,b,by simp [e],eq⟩

omit [DecidableEq N] in
private theorem repeated_color (f : Tree N → C) (cs : List (Frame N)) (t : Tree N)
    (rep : ¬ (colors f cs t).Nodup) :
    ∃ a b d, cs=a++b++d ∧ b≠[] ∧ f (fill b (fill d t))=f (fill d t) := by
  classical
  induction cs with
  | nil => simp [colors] at rep
  | cons c cs ih =>
    by_cases mem : f (fill (c::cs) t) ∈ colors f cs t
    · obtain ⟨a,b,e,eq⟩ := locate_color f cs t mem
      exact ⟨[],c::a,b,by simp [e],by simp,by simpa [e,fill,fill_append] using eq.symm⟩
    · obtain ⟨a,b,d,e,ne,eq⟩ := ih (fun nd => rep (List.nodup_cons.mpr ⟨mem,nd⟩))
      exact ⟨c::a,b,d,by simp [e],ne,eq⟩

section Finite
variable [Fintype N]

def cutoff (N : Type) [Fintype N] := Fintype.card (N × Finset N) + 1

/-- Removal shortens the tree and preserves all available attachment labels. -/
theorem small_context (t : Tree N) (tall : cutoff N ≤ height t) :
    ∃ pre loop s, t=fill pre (fill loop s) ∧ loop≠[] ∧
      tag (fill loop s)=tag s ∧ support (fill loop s)=support s ∧
      (side loop).length ≤ 2^cutoff N := by
  classical
  obtain ⟨outer,small,e,depth⟩ := exact_height t (k := cutoff N) (by simp [cutoff]) tall
  obtain ⟨cs,leaf,es,len⟩ := deepest small
  let f (v : Tree N) := (tag v,support v)
  have rep : ¬ (colors f cs leaf).Nodup := by
    intro nd
    have b := nd.length_le_card
    rw [colors_length] at b
    simp only [names,List.length_append,List.length_map,List.length_cons,List.length_nil] at len
    dsimp [cutoff] at depth
    change cs.length+1 ≤ Fintype.card (N × Finset N) at b
    omega
  obtain ⟨a,b,d,split,ne,same⟩ := repeated_color f cs leaf rep
  let s := fill d leaf
  have form : small = fill a (fill b s) := by simp [s,es,split]
  refine ⟨outer++a,b,s,by simp [e,form],ne,congrArg Prod.fst same,congrArg Prod.snd same,?_⟩
  have sideLen (C : List (Frame N)) : (side C).length = offset 1 (fun _ _ => 1) C := by
    induction C with
    | nil => rfl
    | cons h C ih => cases h <;> simp [side,offset,labels_length,ih,nodes] <;> omega
  have size := nodes_height small
  rw [depth,form] at size
  simp only [nodes,measure_fill] at size
  rw [sideLen]
  omega

variable [AddCommMonoid M]
open scoped Pointwise

def total (f : N → M) (w : List N) : M := (w.map f).sum
def treeWeight (f : N → M) (t : Tree N) : M := total f (labels t)

omit [DecidableEq N] [Fintype N] in
theorem weight_fill (f : N → M) (cs : List (Frame N)) (t : Tree N) :
    treeWeight f (fill cs t) = total f (side cs) + treeWeight f t := by
  induction cs with
  | nil => simp [fill, side, total]
  | cons c cs ih =>
    cases c <;> simp [treeWeight,fill,Frame.put,labels,side,total] at ih ⊢ <;> rw [ih] <;> simp only [add_assoc, add_comm, add_left_comm]

omit [DecidableEq N] in
private theorem finite_weights (f : N → M) (b : Nat) :
    {x : M | ∃ l : List N, l.length ≤ b ∧ total f l = x}.Finite := by
  let values (i : Σ k : Fin (b+1), Fin k.val → N) := total f (List.ofFn i.2)
  apply (Set.finite_range values).subset
  rintro _ ⟨l,le,rfl⟩
  refine ⟨⟨⟨l.length,by omega⟩,fun j => l[j.val]⟩,?_⟩
  simp [values]

def Bases (R : Rules N) (f : N → M) (root : N) (H : Finset N) : Set M :=
  {x | ∃ t, Valid R t ∧ tag t = root ∧ support t = H ∧ height t ≤ cutoff N ∧ treeWeight f t = x}

def Periods (R : Rules N) (f : N → M) (H : Finset N) : Set M :=
  {x | ∃ cs s, tag s ∈ H ∧ Valid R (fill cs s) ∧ tag (fill cs s) = tag s ∧
    (side cs).length ≤ 2^cutoff N ∧ total f (side cs) = x}

private theorem finite_bases (R : Rules N) (f : N → M) (root : N) (H : Finset N) :
    (Bases R f root H).Finite := by
  apply (finite_weights f (2^cutoff N)).subset
  rintro _ ⟨t,_,_,_,ht,rfl⟩
  refine ⟨labels t,?_,rfl⟩
  rw [labels_length]
  exact (nodes_height t).le.trans (Nat.pow_le_pow_right (by decide) ht)

private theorem finite_periods (R : Rules N) (f : N → M) (H : Finset N) :
    (Periods R f H).Finite := by
  apply (finite_weights f (2^cutoff N)).subset
  rintro _ ⟨cs,_,_,_,_,small,rfl⟩
  exact ⟨_,small,rfl⟩

theorem decompose (R : Rules N) (f : N → M) (t : Tree N) (valid : Valid R t) :
    ∃ a ∈ Bases R f (tag t) (support t), ∃ p ∈ AddSubmonoid.closure (Periods R f (support t)),
      treeWeight f t = a + p := by
  classical
  by_cases short : height t ≤ cutoff N
  · exact ⟨_,⟨t,valid,rfl,rfl,short,rfl⟩,0,AddSubmonoid.zero_mem _,(add_zero _).symm⟩
  obtain ⟨pre,loop,s,form,ne,tagEq,supEq,bound⟩ := small_context t (by omega)
  subst t
  let cut := fill pre s
  have tagCut : tag (fill pre (fill loop s)) = tag cut := replace_tag tagEq pre
  have supCut : support (fill pre (fill loop s)) = support cut := by
    simp only [cut, support_fill pre, supEq]
  have cutValid : Valid R cut := replace pre tagEq valid (inside loop (inside pre valid))
  have dec : nodes cut < nodes (fill pre (fill loop s)) := by
    have pos := nodes_positive ne
    simp only [nodes,cut,measure_fill]; omega
  obtain ⟨a,base,p,hp,eq⟩ := decompose R f cut cutValid
  have per : total f (side loop) ∈ Periods R f (support cut) := by
    refine ⟨loop,s,?_,inside pre valid,tagEq,bound,rfl⟩
    exact (support_fill pre s) ▸ Finset.mem_union_right _ (tag_mem s)
  rw [tagCut,supCut]
  refine ⟨a,base,_,AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure per) hp,?_⟩
  have val := weight_fill f pre s
  change treeWeight f cut = _ at val
  rw [weight_fill,weight_fill]
  rw [val] at eq
  calc
    _ = total f (side loop) + (total f (side pre) + treeWeight f s) := by simp only [add_assoc, add_comm, add_left_comm]
    _ = _ := by rw [eq]; simp only [add_assoc, add_comm, add_left_comm]
termination_by nodes t

theorem insert_periods (R : Rules N) (f : N → M) (H : Finset N) {x : M}
    (hx : x ∈ AddSubmonoid.closure (Periods R f H)) (t : Tree N)
    (valid : Valid R t) (hs : H ⊆ support t) :
    ∃ u, Valid R u ∧ tag u = tag t ∧ H ⊆ support u ∧ treeWeight f u = treeWeight f t + x := by
  induction hx using AddSubmonoid.closure_induction generalizing t with
  | mem x hx =>
    obtain ⟨loop,s,ht,good,same,_,rfl⟩ := hx
    obtain ⟨pre,v,rfl,matchTag⟩ := locate_label t (hs ht)
    have loopOk := replace loop matchTag.symm good (inside pre valid)
    have loopTag := (replace_tag matchTag loop).trans (same.trans matchTag.symm)
    refine ⟨fill pre (fill loop v),replace pre loopTag.symm valid loopOk,
      replace_tag loopTag pre,?_,?_⟩
    · intro a ha
      have := hs ha
      simp only [support_fill,Finset.mem_union] at this ⊢
      tauto
    · simp only [weight_fill]; simp only [add_assoc, add_comm, add_left_comm]
  | zero => exact ⟨t,valid,rfl,hs,(add_zero _).symm⟩
  | add x y _ _ ix iy =>
    obtain ⟨v,hv,tv,sv,wv⟩ := ix t valid hs
    obtain ⟨w,hw,tw,sw,ww⟩ := iy v hv sv
    exact ⟨w,hw,tw.trans tv,sw,by rw [ww,wv,add_assoc]⟩

/-- Parikh's theorem for finite binary rules with commutative node weights. -/
theorem spectrum_semilinear (R : Rules N) (f : N → M) (root : N) :
    IsSemilinearSet {x | ∃ t, Valid R t ∧ tag t = root ∧ treeWeight f t = x} := by
  classical
  have eq : {x | ∃ t, Valid R t ∧ tag t = root ∧ treeWeight f t = x} =
      ⋃ (H : Finset N) (a ∈ Bases R f root H), a +ᵥ (AddSubmonoid.closure (Periods R f H) : Set M) := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_vadd_set,SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨t,h,rfl,rfl⟩
      obtain ⟨a,ha,p,hp,eq⟩ := decompose R f t h
      exact ⟨support t,a,ha,p,hp,eq.symm⟩
    · rintro ⟨H,a,⟨t,h,rt,sup,_,rfl⟩,p,hp,rfl⟩
      obtain ⟨v,hv,tv,_,w⟩ := insert_periods R f H hp t h (by rw [sup])
      exact ⟨v,hv,tv.trans rt,w⟩
  rw [eq]
  exact IsSemilinearSet.iUnion (fun H => IsSemilinearSet.biUnion (finite_bases R f root H)
    (fun a _ => (IsSemilinearSet.closure_of_finite (finite_periods R f H)).vadd a))

#print axioms spectrum_semilinear
end Finite
end WellNestedWordProblem.ParikhTrees
