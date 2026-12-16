import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSubgraphs
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPermuted

/-! Adding a vertex embeds the right-angled Artin group in the
semidirect product of the old Artin group and the free group on
the left cosets of the link. The explicit homomorphism back sends
each free basis element to the corresponding conjugate of the new
generator. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Artin
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L:Type} (E:Option L→Option L→Prop)
abbrev Model := Permuted (Base E) (Base E⧸Link E)

def symbol : Option L→Model E
  | none => SemidirectProduct.inl (FreeGroup.of (QuotientGroup.mk 1))
  | some a => SemidirectProduct.inr (gen (oldGraph E) a)

private theorem cross {a:L} (adj:adjacent E a) : Commute (symbol E (some a)) (symbol E none) := by
  have mem : gen (oldGraph E) a∈Link E:=Subgroup.subset_closure ⟨a,adj,rfl⟩
  apply fixes_commute
  change (QuotientGroup.mk (gen (oldGraph E) a*1):Base E⧸Link E)=QuotientGroup.mk 1
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  simpa using mem

def encode : Artin E→*Model E := artinLift (symbol E) (by
  intro a b e
  cases a with
  | none =>
    cases b with
    | none => exact Commute.refl _
    | some b => exact (cross E (Or.inl e)).symm
  | some a =>
    cases b with
    | none => exact cross E (Or.inr e)
    | some b =>
      let f:Base E→*Model E:=SemidirectProduct.inr
      have eq:=congrArg f (gen_commute (E:=oldGraph E) e).eq
      change f (gen (oldGraph E) a)*f (gen (oldGraph E) b)=f (gen (oldGraph E) b)*f (gen (oldGraph E) a)
      simpa only [map_mul] using eq)

@[simp] theorem encode_gen (a:Option L) : encode E (gen E a)=symbol E a := artinLift_gen .. 

noncomputable def basis (q:Base E⧸Link E) : Artin E :=
  includeOld E q.out*gen E none*(includeOld E q.out)⁻¹

theorem basis_mk (g:Base E) : basis E (QuotientGroup.mk g)=includeOld E g*gen E none*(includeOld E g)⁻¹ := by
  obtain ⟨h,eq⟩:=QuotientGroup.mk_out_eq_mul (s:=Link E) g
  have comm:=link_commutes h.val h.property
  unfold basis
  rw [eq,map_mul,mul_inv_rev]
  calc
    _=includeOld E g*(includeOld E h.val*gen E none*(includeOld E h.val)⁻¹)*(includeOld E g)⁻¹ := by simp only [mul_assoc]
    _=_ := by rw [comm.eq,mul_inv_cancel_right]

theorem basis_move (g:Base E) (q:Base E⧸Link E) : basis E (g•q)=includeOld E g*basis E q*(includeOld E g)⁻¹ := by
  induction q using Quotient.inductionOn with
  | h r =>
    change basis E (QuotientGroup.mk (g*r))=includeOld E g*basis E (QuotientGroup.mk r)*(includeOld E g)⁻¹
    rw [basis_mk,basis_mk,map_mul,mul_inv_rev]
    simp only [mul_assoc]

noncomputable def decode : Model E→*Artin E :=
  SemidirectProduct.lift (FreeGroup.lift (basis E)) (includeOld E) (by
    intro g
    apply FreeGroup.ext_hom
    intro q
    simp [basis_move,MulAut.conj_apply])

theorem left_inverse : Function.LeftInverse (decode E) (encode E) := by
  have eq:(decode E).comp (encode E)=MonoidHom.id _ := by
    apply hom_ext
    intro a
    cases a with
    | none => simp [symbol,decode,basis_mk]
    | some a => simp [symbol,decode]
  exact fun g=>DFunLike.congr_fun eq g

#print axioms left_inverse
end WellNestedWordProblem.MalnormalSpecialQuotients.Artin

