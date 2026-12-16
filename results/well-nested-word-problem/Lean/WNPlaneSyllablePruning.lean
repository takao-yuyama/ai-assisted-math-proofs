import WNParikhTrees

/-! Remove all repeated annotated names on a path. The removed loops
are reinserted in the original tree, where every attachment name occurs.
This makes the total amount removed into a single pumpable increment. -/
namespace WNPlane.SyllablePruning
open TreeAdjoiningLanguages.HeadFiniteFibers
open WellNestedWordProblem.ParikhTrees
variable {N M : Type} [DecidableEq N] [AddCommMonoid M]

private abbrev DTree := TreeAdjoiningLanguages.HeadFiniteFibers.Tree

def Simple (t : DTree N) : Prop := ¬∃(p q : List (Frame N)) (s : DTree N),
  t=fill p (fill q s) ∧ q≠[] ∧ tag (fill q s)=tag s

def increments (R : Rules N) (f : N→M) (H : Finset N) : Set M :=
  {v | ∃(q : List (Frame N)) (s : DTree N),tag s∈H ∧ Valid R (fill q s) ∧
    tag (fill q s)=tag s ∧ total f (side q)=v}

theorem shrink (R : Rules N) (f : N→M) (H : Finset N) (t : DTree N)
    (valid : Valid R t) (contained : support t⊆H) :
    ∃ s : DTree N,Valid R s ∧ tag s=tag t ∧ Simple s ∧
      ∃v∈AddSubmonoid.closure (increments R f H),treeWeight f t=treeWeight f s+v := by
  classical
  by_cases simple : Simple t
  · exact ⟨t,valid,rfl,simple,0,AddSubmonoid.zero_mem _,(add_zero _).symm⟩
  obtain ⟨pre,q,u,rfl,nonempty,same⟩ := not_not.mp simple
  let short := fill pre u
  have tagEq : tag (fill pre (fill q u))=tag short := replace_tag same pre
  have ok : Valid R short := replace pre same valid (inside q (inside pre valid))
  have sub : support short⊆H := by
    intro a ha
    apply contained
    simp only [short,support_fill,Finset.mem_union] at ha ⊢
    tauto
  have less : nodes short<nodes (fill pre (fill q u)) := by
    have pos := nodes_positive nonempty
    simp only [short,nodes,measure_fill]; omega
  obtain ⟨s,good,st,simple,v,hv,eq⟩ := shrink R f H short ok sub
  have occurs : tag u∈H := by
    apply sub
    rw [show short=fill pre u from rfl,support_fill]
    apply Finset.mem_union_right
    cases u <;> simp [support,labels,tag]
  have inc : total f (side q)∈increments R f H := ⟨q,u,occurs,inside pre valid,same,rfl⟩
  refine ⟨s,good,st.trans tagEq.symm,simple,_,AddSubmonoid.add_mem _ hv (AddSubmonoid.subset_closure inc),?_⟩
  calc treeWeight f (fill pre (fill q u)) = treeWeight f short+total f (side q) := by
         simp only [short,weight_fill]; ac_rfl
       _ = _ := by rw [eq,add_assoc]
termination_by nodes t

theorem add_increments (R : Rules N) (f : N→M) {H : Finset N} {x : M}
    (hx : x∈AddSubmonoid.closure (increments R f H)) (t : DTree N)
    (valid : Valid R t) (hs : H⊆support t) :
    ∃u,Valid R u ∧ tag u=tag t ∧ H⊆support u ∧ treeWeight f u=treeWeight f t+x := by
  induction hx using AddSubmonoid.closure_induction generalizing t with
  | mem x h =>
    obtain ⟨q,s,hq,good,same,rfl⟩ := h
    obtain ⟨p,v,rfl,root⟩ := locate_label t (hs hq)
    have ok := replace q root.symm good (inside p valid)
    have et := (replace_tag root q).trans (same.trans root.symm)
    refine ⟨fill p (fill q v),replace p et.symm valid ok,replace_tag et p,?_,?_⟩
    · intro a ha
      have v := hs ha
      simp only [support_fill,Finset.mem_union] at v ⊢
      tauto
    · simp only [weight_fill]; ac_rfl
  | zero => exact ⟨t,valid,rfl,hs,(add_zero _).symm⟩
  | add x y _ _ ix iy =>
    obtain ⟨v,hv,tv,sv,wv⟩ := ix t valid hs
    obtain ⟨u,hu,tu,su,wu⟩ := iy v hv sv
    exact ⟨u,hu,tu.trans tv,su,by rw [wu,wv,add_assoc]⟩

theorem compress (R : Rules N) (f : N→M) (t : DTree N) (valid : Valid R t) :
    ∃ s : DTree N,Valid R s ∧ tag s=tag t ∧ Simple s ∧ ∃v:M,
      treeWeight f t=treeWeight f s+v ∧
      ∀n:ℕ,∃u,Valid R u ∧ tag u=tag t ∧ treeWeight f u=treeWeight f t+n • v := by
  obtain ⟨s,ok,root,simple,v,hv,eq⟩ := shrink R f (support t) t valid (by rfl)
  refine ⟨s,ok,root,simple,v,eq,fun n => ?_⟩
  obtain ⟨u,hu,tu,_,wu⟩ := add_increments R f ((AddSubmonoid.closure _).nsmul_mem hv n) t valid (by rfl)
  exact ⟨u,hu,tu,wu⟩

#print axioms compress
end WNPlane.SyllablePruning
