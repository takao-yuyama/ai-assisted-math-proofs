import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open scoped BigOperators
variable {R:Type} [Fintype R] (D:R→Type) [∀r,Fintype (D r)]

abbrev valence (r:R):ℕ:=Fintype.card (D r)
noncomputable def degree:ℕ:=∏r,(valence D r-1)
noncomputable def multiplicity (r:R):ℕ:=degree D/(valence D r-1)

theorem normalized (r:R):multiplicity D r*(valence D r-1)=degree D:=
  Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

theorem positive (two:∀r,2≤valence D r):0<degree D:=
  Finset.prod_pos (fun r _=>by have:=two r;omega)

theorem extra (two:∀r,2≤valence D r) (r:R):0<multiplicity D r:=by
  have p:=positive D two
  have eq:=normalized D r
  by_contra! zero
  simp [Nat.eq_zero_of_le_zero zero] at eq
  omega

/-- One copy is indexed by its omitted incidence and a sheet number. -/
abbrev Copy (r:R):=D r×Fin (multiplicity D r)
abbrev Over (r:R) (d:D r):={j:D r // j≠d}×Fin (multiplicity D r)

theorem at_port (r:R) (d:D r):Nat.card (Over D r d)=degree D:=by
  classical
  have h:Fintype.card {j:D r // j≠d}=valence D r-1:=by
    simpa using Fintype.card_subtype_compl (fun j:D r=>j=d)
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,h,Nat.mul_comm,normalized]

noncomputable def attach (r:R) (d:D r):Fin (degree D)≃Over D r d:=by
  classical
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,at_port])

/-- At each incidence all k source sheets have distinct ends. Their
image consists of exactly the vertex copies that retain this incidence. -/
noncomputable def endAt (r:R) (d:D r) (s:Fin (degree D)):Copy D r:=
  let v:=attach D r d s
  (v.1.val,v.2)

theorem ends (r:R) (d:D r):Function.Injective (endAt D r d) ∧
    ∀c:Copy D r,(∃s,endAt D r d s=c) ↔ c.1≠d:=by
  constructor
  · intro i j eq
    apply (attach D r d).injective
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun z:Copy D r=>z.2) eq)
  · rintro ⟨u,n⟩
    constructor
    · rintro ⟨s,eq⟩;exact (congrArg Prod.fst eq) ▸ (attach D r d s).1.property
    · intro ne; exact ⟨(attach D r d).symm (⟨u,ne⟩,n),by simp [endAt]⟩

theorem vertex_count (two:∀r,2≤valence D r) (r:R):
    Nat.card (Copy D r)=degree D+multiplicity D r:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,←normalized D r]
  change valence D r*multiplicity D r=_ 
  have e:valence D r=(valence D r-1)+1:=by have:=two r;omega
  conv_lhs=>rw [e,Nat.add_mul]
  simp [Nat.mul_comm]

/-- Cyclic edge spaces contribute zero Euler characteristic. The
rigid vertices give strictly positive excess over k full copies. -/
theorem rank_improvement {S:Type} [Fintype S] (two:∀r,2≤valence D r)
    (rigid:R→ℕ) (other:S→ℕ) (active:∃r,0<rigid r):
    degree D*((∑r,rigid r)+(∑s,other s)) <
      (∑r,Nat.card (Copy D r)*rigid r)+(∑s,degree D*other s):=by
  obtain ⟨r,live⟩:=active
  have pos:0<∑u,multiplicity D u*rigid u:=
    lt_of_lt_of_le (Nat.mul_pos (extra D two r) live) (Finset.single_le_sum (fun i _=>Nat.zero_le (multiplicity D i*rigid i)) (Finset.mem_univ r))
  simp only [vertex_count D two,Nat.add_mul,Finset.sum_add_distrib,Nat.mul_add,Finset.mul_sum]
  omega

#print axioms ends
#print axioms rank_improvement
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
