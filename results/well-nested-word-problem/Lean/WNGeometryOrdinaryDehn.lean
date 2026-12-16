import WNGeometryOrdinaryPresentation

/-! The Dehn bound in the usual product-of-conjugates formulation. -/
namespace WellNestedWordProblem.Geometry.Electric.Combing
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Relative
variable {F : Type} [Group F]

def SignedConjugate (R : List F) (v : F) : Prop :=
  ∃ r∈R, ∃ x, v=x*r*x⁻¹ ∨ v=x*r⁻¹*x⁻¹

private theorem SignedConjugate.conj {R : List F} {v : F} (q : SignedConjugate R v) (y : F) :
    SignedConjugate R (y*v*y⁻¹) := by
  obtain ⟨r,hr,x,rfl|rfl⟩ := q
  · exact ⟨r,hr,y*x,Or.inl (by group)⟩
  · exact ⟨r,hr,y*x,Or.inr (by group)⟩

private theorem SignedConjugate.inverse {R : List F} {v : F} (q : SignedConjugate R v) :
    SignedConjugate R v⁻¹ := by
  obtain ⟨r,hr,x,rfl|rfl⟩ := q
  · exact ⟨r,hr,x,Or.inr (by group)⟩
  · exact ⟨r,hr,x,Or.inl (by group)⟩

private theorem conjugation_product (vs : List F) (x : F) :
    (vs.map (fun y => x*y*x⁻¹)).prod=x*vs.prod*x⁻¹ := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.prod_cons,ih]; group

theorem NormalArea.conjugates {R : List F} {a b : F} {k : Nat} (q : NormalArea R a b k) :
    ∃ vs : List F, vs.length=k ∧ (∀v∈vs,SignedConjugate R v) ∧ vs.prod=a*b⁻¹ := by
  induction q with
  | refl a => exact ⟨[],rfl,by simp,by simp⟩
  | @sym a b k q ih =>
    obtain ⟨vs,len,all,prod⟩ := ih
    refine ⟨(vs.map (fun v=>v⁻¹)).reverse,by simp [len],?_,?_⟩
    · intro y hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
      exact (all v hv).inverse
    · rw [←List.prod_inv_reverse,prod]; group
  | @trans a b k c l h q ih jh =>
    obtain ⟨us,ul,ua,up⟩ := ih
    obtain ⟨vs,vl,va,vp⟩ := jh
    refine ⟨us++vs,by simp [ul,vl],?_,?_⟩
    · intro t ht; exact (List.mem_append.mp ht).elim (ua t) (va t)
    · rw [List.prod_append,up,vp]; group
  | @mul a b k c d l h q ih jh =>
    obtain ⟨us,ul,ua,up⟩ := ih
    obtain ⟨vs,vl,va,vp⟩ := jh
    refine ⟨us++vs.map (fun z => b*z*b⁻¹),by simp [ul,vl],?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact ua t ht
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        exact (va v hv).conj b
    · rw [List.prod_append,up,conjugation_product,vp]; group
  | relator r hr =>
    refine ⟨[r],rfl,?_,by simp⟩
    intro v hv
    have : v=r := by simpa using hv
    exact ⟨r,hr,1,Or.inl (by simp [this])⟩

variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
attribute [local instance] toGroup

/-- A finite list of ordinary free-group relators such that a signed word
is trivial in G if and only if it is a product of at most L times its
length conjugates of the relators or their inverses. -/
theorem ordinary_linear_dehn (m : Marking ev) (P : Presentation A)
    (big : Powers.BigPowers A.gen) (embedded : HyperbolicallyEmbedded m P) :
    ∃ (rels : List (FreeGroup T)) (L : Nat), (∀ r∈rels, FreeGroup.lift ev r=1) ∧
      ∀ w : List (T × Bool), FreeGroup.lift ev (ordinaryWord w)=1 ↔
        ∃ vs : List (FreeGroup T), vs.length≤L*w.length ∧
          (∀ v∈vs,SignedConjugate rels v) ∧ ordinaryWord w=vs.prod := by
  obtain ⟨rels,L,valid,fill⟩ := ordinary_linear_presentation m P big embedded
  refine ⟨rels,L,valid,fun w => ⟨?_,?_⟩⟩
  · intro null
    obtain ⟨k,bound,q⟩ := (fill w).mp null
    obtain ⟨vs,hk,hv,hp⟩ := q.conjugates
    exact ⟨vs,hk ▸ bound,hv,by simpa using hp.symm⟩
  · rintro ⟨vs,bound,all,prod⟩
    rw [prod,map_list_prod]
    apply List.prod_eq_one
    intro v hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨r,hr,x,rfl|rfl⟩ := all y hy <;> simp [valid r hr]

#print axioms ordinary_linear_dehn
end WellNestedWordProblem.Geometry.Electric.Combing
