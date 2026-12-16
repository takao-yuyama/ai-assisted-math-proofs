import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantCover
import WellNestedWordProblem.CubicalGeometry.FillingNormalWords

/-! A finite-index normal cover may prescribe finite-index
subgroups in every induced peripheral. One finite-index normal
subgroup of each original peripheral meets all these requirements,
and every smaller normal kernel gives the corresponding equivariant
filling of the cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover
noncomputable section
variable {G I:Type} [Group G] (B:Subgroup G) [B.Normal] (P:I→Subgroup G)

def domain (i:I) : Subgroup (P i) := B.comap (P i).subtype

def into (i:I) (q:G⧸B) : domain B P i →* B where
  toFun n:=⟨q.out⁻¹*n.val.val*q.out,by simpa using (inferInstance:B.Normal).conj_mem _ n.property q.out⁻¹⟩
  map_one':=Subtype.ext (by simp)
  map_mul' a b:=Subtype.ext (by change q.out⁻¹*(a.val.val*b.val.val)*q.out=(q.out⁻¹*a.val.val*q.out)*(q.out⁻¹*b.val.val*q.out); group)

def peripheral (i:I) (q:G⧸B) : Subgroup B := (into B P i q).range

def localKernel (N:(i:I)→Subgroup (P i)) (i:I) (q:G⧸B) : Subgroup (peripheral B P i q) :=
  ((N i).subgroupOf (domain B P i)).map (into B P i q).rangeRestrict

theorem local_normal (N:(i:I)→Subgroup (P i)) (normal:∀i,(N i).Normal) (i:I) (q:G⧸B) :
    (localKernel B P N i q).Normal := by
  let _ := normal i
  exact Subgroup.Normal.map (inferInstanceAs ((N i).subgroupOf (domain B P i)).Normal) _ (into B P i q).rangeRestrict_surjective

theorem local_finite_index (N:(i:I)→Subgroup (P i)) (finite_:∀i,(N i).FiniteIndex) (i:I) (q:G⧸B) :
    (localKernel B P N i q).FiniteIndex := by
  let _ := finite_ i
  exact Subgroup.FiniteIndex.map_of_surjective _ (into B P i q).rangeRestrict_surjective

theorem selected_threshold [B.FiniteIndex] (J:I→Type) [∀i,Finite (J i)] (r:(i:I)→J i→G⧸B)
    (U:(i:I)→(q:J i)→Subgroup (peripheral B P i (r i q))) [finiteU:∀i q,(U i q).FiniteIndex] :
    ∃T:(i:I)→FiniteIndexNormalSubgroup (P i),
      (∀i,(T i).toSubgroup≤domain B P i) ∧ ∀N:(i:I)→Subgroup (P i),(∀i,N i≤(T i).toSubgroup) →
      ∀i q,localKernel B P N i (r i q)≤U i q := by
  classical
  let A (i:I) := domain B P i
  let D (i:I) : Subgroup (A i) := ⨅q:J i,(U i q).comap (into B P i (r i q)).rangeRestrict
  let _ (i:I) : (A i).FiniteIndex := inferInstanceAs (B.comap (P i).subtype).FiniteIndex
  let _ (i:I) : (D i).FiniteIndex := Subgroup.finiteIndex_iInf (fun q=>by
    let _ := finiteU i q
    let f : A i →* peripheral B P i (r i q) := (into B P i (r i q)).rangeRestrict
    change ((U i q).comap f).FiniteIndex
    infer_instance)
  let E (i:I) := (D i).map (A i).subtype
  let _ (i:I) : (E i).FiniteIndex := ⟨by
    rw [show E i=(D i).map (A i).subtype from rfl,Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=D i)) (Subgroup.FiniteIndex.index_ne_zero (H:=A i))⟩
  let T (i:I) := FiniteIndexNormalSubgroup.ofSubgroup (E i).normalCore
  refine ⟨T,?_,?_⟩
  · intro i a ha
    obtain ⟨x,_,rfl⟩:=(E i).normalCore_le ha
    exact x.property
  · intro N small i q b hb
    obtain ⟨x,hx,rfl⟩:=hb
    have p: x.val∈E i := (E i).normalCore_le (small i hx)
    obtain ⟨t,ht,et⟩:=p
    have eq:t=x := Subtype.ext et
    subst t
    exact Subgroup.mem_iInf.mp ht q

theorem threshold [B.FiniteIndex] (U:(i:I)→(q:G⧸B)→Subgroup (peripheral B P i q)) [∀i q,(U i q).FiniteIndex] :
    ∃T:(i:I)→FiniteIndexNormalSubgroup (P i),
      (∀i,(T i).toSubgroup≤domain B P i) ∧ ∀N:(i:I)→Subgroup (P i),(∀i,N i≤(T i).toSubgroup) →
      ∀i q,localKernel B P N i q≤U i q :=
  selected_threshold B P (fun _=>G⧸B) (fun _ q=>q) U

theorem induced_relations (N:(i:I)→Subgroup (P i)) (at_:∀i,N i≤domain B P i) :
    induced B {g:G|∃(i:I) (n:N i),n.val.val=g} =
      {b:B|∃(i:I) (q:G⧸B) (k:localKernel B P N i q),k.val.val=b} := by
  ext b
  constructor
  · rintro ⟨q,r,⟨i,n,rfl⟩,eq⟩
    let t:domain B P i:=⟨n.val,at_ i n.property⟩
    let k:localKernel B P N i q:=⟨(into B P i q).rangeRestrict t,⟨t,n.property,rfl⟩⟩
    exact ⟨i,q,k,Subtype.ext eq.symm⟩
  · rintro ⟨i,q,⟨k,t,ht,rfl⟩,rfl⟩
    exact ⟨q,t.val.val,⟨i,⟨t.val,ht⟩,rfl⟩,rfl⟩

#print axioms threshold
#print axioms induced_relations
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

