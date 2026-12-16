import WNGeometryPolePair

/-! At a separated pair of attracting and repelling poles in a Peano
continuum, a positive power preserves an actual complementary component.
Disjoint neighbourhoods of the poles leave a compact separator which
meets only finitely many components. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]

omit [CompactSpace X] [T2Space X] in
private theorem finite_components {Y:Set X} (op:IsOpen Y) {B:Set X} (compact:IsCompact B) (inside:B⊆Y) :
    Set.Finite ((fun x=>connectedComponentIn Y x) '' B) := by
  classical
  let f (x:B) := connectedComponentIn Y x.val
  have cover : B⊆⋃x:B,f x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_connectedComponentIn (inside hx)⟩
  obtain ⟨s,all⟩ := compact.elim_finite_subcover f (fun _=>op.connectedComponentIn) cover
  apply (s.finite_toSet.image f).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hit⟩ := mem_iUnion₂.mp (all hx)
  exact ⟨y,hy,connectedComponentIn_eq hit⟩

omit [CompactSpace X] [T2Space X] [LocallyConnectedSpace X] in
private theorem point_fixed_pow (f:X≃ₜX) {x:X} (fixed:f x=x) (n:Nat) : (f^n) x=x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,Homeomorph.mul_apply,fixed,ih]

omit [CompactSpace X] [T2Space X] [LocallyConnectedSpace X] in
private theorem invariant_complement (f:X≃ₜX) (p q:X) (fixP:f p=p) (fixQ:f q=q) :
    f '' ({p,q}:Set X)ᶜ=({p,q}:Set X)ᶜ := by
  rw [f.image_compl]; simp [fixP,fixQ]

private theorem repeat_side (f:X≃ₜX) (p q:X) (ne:p≠q) (fixed:f p=p) (repels:f q=q)
    {x:X} (orig:x∈({p,q}:Set X)ᶜ)
    (pole:p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x))
    (toward:∀V:Set X,IsOpen V → q∈V → ∃N:Nat,∀n,N≤n → (f^n) x∈V) :
    ∃n:Nat,0<n ∧ (f^n) '' connectedComponentIn ({p,q}:Set X)ᶜ x=connectedComponentIn ({p,q}:Set X)ᶜ x := by
  classical
  let Y := ({p,q}:Set X)ᶜ
  let D := connectedComponentIn Y x
  have openY : IsOpen Y := ((Set.finite_singleton q).insert p).isClosed.isOpen_compl
  obtain ⟨U,V,opU,opV,pu,qv,dis⟩ := t2_separation ne
  let B := (U∪V)ᶜ
  have compact : IsCompact B := (opU.union opV).isClosed_compl.isCompact
  have inside : B⊆Y := by
    intro z hz; change z∉({p,q}:Set X)
    simp only [mem_insert_iff,mem_singleton_iff]; rintro (rfl|rfl)
    · exact hz (Or.inl pu)
    · exact hz (Or.inr qv)
  let E := (fun y=>connectedComponentIn Y y) '' B
  have finite : E.Finite := finite_components openY compact inside
  obtain ⟨N,past⟩ := toward V opV qv
  have inE (n:Nat) (large:N≤n) : (f^n) '' D∈E := by
    let A := (f^n) '' D
    have pA : p∈closure A := by
      rw [show closure A=(f^n) '' closure D from ((f^n).image_closure D).symm]
      exact ⟨p,pole,point_fixed_pow f fixed n⟩
    obtain ⟨l,lU,lA⟩ := mem_closure_iff.mp pA U opU pu
    have right : (f^n) x∈A := ⟨x,mem_connectedComponentIn orig,rfl⟩
    have cross : (B∩A).Nonempty := by
      by_contra fail
      have covers : A⊆U∪V := by
        intro w hw; by_contra miss; exact fail ⟨w,miss,hw⟩
      have conn : IsPreconnected A := isPreconnected_connectedComponentIn.image _ (f^n).continuous.continuousOn
      have left := conn.subset_left_of_subset_union opU opV dis covers ⟨l,lA,lU⟩
      exact Set.disjoint_left.mp dis (left right) (past n large)
    obtain ⟨b,bB,ba⟩ := cross
    have shape : A=connectedComponentIn Y ((f^n) x) := by
      change (f^n) '' connectedComponentIn Y x=_
      rw [(f^n).image_connectedComponentIn orig,invariant_complement _ p q (point_fixed_pow f fixed _) (point_fixed_pow f repels _)]
    refine ⟨b,bB,?_⟩
    exact (shape.trans (connectedComponentIn_eq (shape ▸ ba))).symm
  let _ : Finite E := finite.to_subtype
  let tab (n:Nat) : E := ⟨(f^(N+n)) '' D,inE _ (Nat.le_add_right ..)⟩
  have no : ¬Function.Injective tab := fun inj=>Finite.false (Finite.of_injective tab inj)
  unfold Function.Injective at no; push Not at no
  obtain ⟨i,j,same,dist⟩ := no
  have result {u v:Nat} (less:u<v) (match_:tab u=tab v) :
      ∃n:Nat,0<n ∧ (f^n) '' D=D := by
    refine ⟨v-u,by omega,?_⟩
    have eq : (f^(N+u)) '' D=(f^(N+v)) '' D := congrArg Subtype.val match_
    apply (f^(N+u)).injective.image_injective
    rw [←Set.image_comp]
    have comp : (f^(N+u)) ∘ (f^(v-u))=⇑(f^(N+v)) := by
      ext z; have h : N+v=N+u+(v-u) := by omega
      rw [h,pow_add f (N+u) (v-u)]; rfl
    rw [comp,eq]
  rcases Nat.lt_or_gt_of_ne dist with l|r
  · exact result l same
  · exact result r same.symm

theorem periodic_component [ConnectedSpace X] (f:X≃ₜX) (p q:X) (different:p≠q)
    (fixed:f p=p) (repels:f q=q)
    (forward:∀x,x≠q → ∀V:Set X,IsOpen V → p∈V → ∃N:Nat,∀n,N≤n → (f^n) x∈V)
    (back:∀x,x≠p → ∀V:Set X,IsOpen V → q∈V → ∃N:Nat,∀n,N≤n → (f⁻¹^n) x∈V)
    {x:X} (orig:x∈({p,q}:Set X)ᶜ) :
    ∃n:Nat,0<n ∧ (f^n) '' connectedComponentIn ({p,q}:Set X)ᶜ x=connectedComponentIn ({p,q}:Set X)ᶜ x := by
  classical
  let Y := ({p,q}:Set X)ᶜ
  let D := connectedComponentIn Y x
  have mem : x∈D := mem_connectedComponentIn orig
  have openD : IsOpen D := (((Set.finite_singleton q).insert p).isClosed.isOpen_compl).connectedComponentIn
  have meets : p∈closure D ∨ q∈closure D := by
    by_contra! none
    have sub : closure D⊆Y := by
      intro z h; change z∉({p,q}:Set X)
      simp only [mem_insert_iff,mem_singleton_iff]; rintro (rfl|rfl)
      · exact none.1 h
      · exact none.2 h
    have closed : IsClosed D := closure_subset_iff_isClosed.mp
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure mem) sub)
    rcases isClopen_iff.mp ⟨closed,openD⟩ with empty|all
    · exact Set.nonempty_iff_ne_empty.mp ⟨x,mem⟩ empty
    · have pp : p∈D := all ▸ mem_univ _; exact (connectedComponentIn_subset Y x pp) (by simp)
  rcases meets with left|right
  · have pp : f⁻¹ p=p := by change f.symm p=p; exact (congrArg f.symm fixed).symm.trans (f.symm_apply_apply p)
    have qq : f⁻¹ q=q := by change f.symm q=q; exact (congrArg f.symm repels).symm.trans (f.symm_apply_apply q)
    obtain ⟨n,positive,perm⟩ := repeat_side f⁻¹ p q different pp qq orig left (back x (fun eq=>orig (by simp [eq])))
    refine ⟨n,positive,?_⟩; rw [inv_pow] at perm
    have result := congrArg (fun S:Set X=>(f^n) '' S) perm
    change (f^n) '' ((f^n).symm '' D)=(f^n) '' D at result
    have eq : (f^n) '' ((f^n).symm '' D)=D := by rw [(f^n).image_symm,(f^n).image_preimage]
    exact result.symm.trans eq
  · have swap : ({q,p}:Set X)=({p,q}:Set X) := by ext z; simp [or_comm]
    obtain ⟨n,positive,perm⟩ := repeat_side f q p different.symm repels fixed (x:=x) (swap ▸ orig)
      (by rw [swap]; exact right) (forward x (fun eq=>orig (by simp [eq])))
    exact ⟨n,positive,by rwa [swap] at perm⟩

#print axioms periodic_component
end WellNestedWordProblem.Geometry.RayBoundary
