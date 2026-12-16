import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantThreshold

/-! Use one conjugate of each peripheral for every double coset
in the finite cover. Repetitions among the conjugates contribute
only conjugate relators to the cover presentation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover
variable {G I:Type} [Group G] (B:Subgroup G) [B.Normal] (P:I→Subgroup G)

abbrev Classes (i:I) := MulAction.orbitRel.Quotient (P i) (G⧸B)
abbrev Label := (i:I) × Classes B P i

theorem represents (i:I) (q:G⧸B) :
    ∃(c:Classes B P i) (p:P i) (b:B),q.out=p.val*c.out.out*b.val := by
  let c:Classes B P i:=Quotient.mk _ q
  have rel : MulAction.orbitRel (P i) (G⧸B) q c.out := Quotient.exact (Quotient.out_eq c).symm
  obtain ⟨p,hp⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
  have eq : (QuotientGroup.mk (p.val*c.out.out) : G⧸B)=q := by
    change p.val • (QuotientGroup.mk c.out.out : G⧸B)=q
    rw [QuotientGroup.out_eq']
    exact hp
  obtain ⟨b,eb⟩:=QuotientGroup.mk_out_eq_mul (s:=B) (p.val*c.out.out)
  exact ⟨c,p,b,eq ▸ eb⟩

def raw (N:(i:I)→Subgroup (P i)) : Set G := {g | ∃(i:I) (n:N i),n.val.val=g}

def reducedRelations (N:(i:I)→Subgroup (P i)) : Set B :=
  {b | ∃(j:Label B P) (k:localKernel B P N j.1 j.2.out),k.val.val=b}

theorem reduced_closure (N:(i:I)→Subgroup (P i)) (normal:∀i,(N i).Normal) (at_:∀i,N i≤domain B P i) :
    Subgroup.normalClosure (induced B (raw P N))=Subgroup.normalClosure (reducedRelations B P N) := by
  let L:=Subgroup.normalClosure (reducedRelations B P N)
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro t ⟨q,z,⟨i,n,rfl⟩,eq⟩
    obtain ⟨c,p,b,rep⟩:=represents B P i q
    let n':P i:=p⁻¹*n.val*p
    have hn:n'∈N i:=by simpa [n'] using (normal i).conj_mem n.val n.property p⁻¹
    let a:domain B P i:=⟨n',at_ i hn⟩
    let k:localKernel B P N i c.out:=⟨(into B P i c.out).rangeRestrict a,⟨a,hn,rfl⟩⟩
    have r: k.val.val∈L := Subgroup.subset_normalClosure ⟨⟨i,c⟩,k,rfl⟩
    have z:t=b⁻¹*k.val.val*b := Subtype.ext (by
      change t.val=b.val⁻¹*(c.out.out⁻¹*(p.val⁻¹*n.val.val*p.val)*c.out.out)*b.val
      rw [eq,rep]
      group)
    rw [z]
    simpa using (inferInstance:L.Normal).conj_mem k.val.val r b⁻¹
  · apply Subgroup.normalClosure_le_normal
    rintro t ⟨⟨i,c⟩,k,rfl⟩
    apply Subgroup.subset_normalClosure
    rw [raw,induced_relations B P N at_]
    exact ⟨i,c.out,k,rfl⟩

theorem mem_peripheral (i:I) (q:G⧸B) (b:B) :
    b∈peripheral B P i q ↔ q.out*b.val*q.out⁻¹∈P i := by
  constructor
  · rintro ⟨n,rfl⟩
    change q.out*(q.out⁻¹*n.val.val*q.out)*q.out⁻¹∈P i
    simpa [mul_assoc] using n.val.property
  · intro mem
    let p:P i:=⟨q.out*b.val*q.out⁻¹,mem⟩
    have hp:p∈domain B P i := (inferInstance:B.Normal).conj_mem b.val b.property q.out
    exact ⟨⟨p,hp⟩,Subtype.ext (by change q.out⁻¹*(q.out*b.val*q.out⁻¹)*q.out=b.val; group)⟩

#print axioms reduced_closure
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

