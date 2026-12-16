import WellNestedWordProblem.CubicalGeometry.ProductControl
import WellNestedWordProblem.CubicalGeometry.LinkProductLifts
import Mathlib.Data.List.Forall2

namespace WellNestedWordProblem.CubicalGeometry.LinkProducts
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.Geometry MullerSchupp.CenterGeometry
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G T I V:Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]
variable {F:Family H} {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

noncomputable def slotCost (m:Marking ev) (r t:ℕ→G):ℕ→ℕ
  | 0=>0
  | k+1=>slotCost m r t k + (m.norm.len (r k*t k)+1+m.norm.len (t k)⁻¹)

private def encode (j:ℕ→I) (r t:ℕ→G) (b:∀i,H (j i)):ℕ→List (Factor H)
  | 0=>[]
  | k+1=>encode j r t b k ++ [.inl (r k*t k),.inr ⟨j k,b k⟩,.inl (t k)⁻¹]

omit [Fintype I] [DecidableEq (Coset H)] in
private theorem price (m:Marking ev) (j:ℕ→I) (r t:ℕ→G) (b:∀i,H (j i)) (k:ℕ):
    ((encode j r t b k).map (factorCost m)).sum=slotCost m r t k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [encode,slotCost,ih,factorCost,Nat.add_assoc]

omit [Fintype I] [DecidableEq (Coset H)] in
private theorem value (j:ℕ→I) (r t:ℕ→G) (b:∀i,H (j i)) (k:ℕ):
    ((encode j r t b k).map factorValue).prod=partialProduct (fun i=>r i*(MulAut.conj (t i) (b i).val)) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [encode,partialProduct,ih,factorValue,MulAut.conj_apply,mul_assoc]

omit [Fintype I] [DecidableEq (Coset H)] in
private theorem decode {Q:Type} [Group Q] (π:G→*Q) (K:(i:I)→Subgroup (H i)) (j:ℕ→I) (r t:ℕ→G)
    (b:∀i,H (j i)) (k:ℕ) (z:List G)
    (rel:List.Forall₂ (fun a g=>g∈factorSet π K a) (encode j r t b k) z):
    ∃v:∀i,H (j i),(∀i,i<k→π (v i).val=π (b i).val) ∧
      partialProduct (fun i=>r i*MulAut.conj (t i) (v i).val) k=z.prod := by
  induction k generalizing z with
  | zero => cases rel; exact ⟨b,fun _ _=>rfl,rfl⟩
  | succ k ih =>
    let pre:=encode j r t b k
    let post:List (Factor H):=[.inl (r k*t k),.inr ⟨j k,b k⟩,.inl (t k)⁻¹]
    change List.Forall₂ _ (pre++post) z at rel
    have first:=List.forall₂_take_append z pre post rel.flip
    have last:=List.forall₂_drop_append z pre post rel.flip
    obtain ⟨v,unchanged,prod⟩:=ih (z.take pre.length) first.flip
    have suffix:=last.flip
    obtain ⟨a,l,ha,sl,eq⟩:=List.forall₂_cons_left_iff.mp suffix
    obtain ⟨y,vv,hy,sv,rfl⟩:=List.forall₂_cons_left_iff.mp sl
    obtain ⟨u,tail,hu,st,rfl⟩:=List.forall₂_cons_left_iff.mp sv
    cases st
    have ha':a=r k*t k:=ha
    have hu':u=(t k)⁻¹:=hu
    obtain ⟨y',ey,_,py⟩:=hy
    let v':=(Function.update v k y')
    have before:∀i,i<k→v i=v' i := by
      intro i ne
      exact (Function.update_of_ne (by omega : i≠k) y' v).symm
    refine ⟨v',?_,?_⟩
    · intro i l
      by_cases h:i=k
      · subst i; simpa [v',ey] using py
      · rw [←before i (by omega)]; exact unchanged i (by omega)
    · have old:partialProduct (fun i=>r i*MulAut.conj (t i) (v' i).val) k=
          partialProduct (fun i=>r i*MulAut.conj (t i) (v i).val) k := by
        have aux (l:ℕ) (hl:l≤k): partialProduct (fun i=>r i*MulAut.conj (t i) (v' i).val) l=
            partialProduct (fun i=>r i*MulAut.conj (t i) (v i).val) l := by
          induction l with
          | zero=>rfl
          | succ u ih=>rw [partialProduct,partialProduct,ih (by omega),←before u (by omega)]
        exact aux k le_rfl
      rw [partialProduct,old,prod]
      conv_rhs => rw [←List.take_append_drop pre.length z,List.prod_append,eq]
      simp [v',ey,ha',hu',MulAut.conj_apply,mul_assoc]

omit [Fintype I] [DecidableEq (Coset H)] in
private theorem encoded_length (j:ℕ→I) (r t:ℕ→G) (b:∀i,H (j i)) (n:ℕ):
    (encode j r t b n).length=3*n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [encode,ih,Nat.mul_succ]

omit [Fintype I] [DecidableEq (Coset H)] in
/-- A single uniform bounded-product test lifts a whole link polygon,
including the specified images of each individual transporter. The
stabilizers along it can be arbitrary conjugates of the given groups. -/
theorem transporters_of_lifts {Q:Type} [Group Q] (π:G→*Q) (K:(i:I)→Subgroup (H i)) [MulAction G V] {m:Marking ev}
    (a:ℕ→V) (r t:ℕ→G) (j:ℕ→I) (n:ℕ)
    (fix:∀i,i<n→MulAction.stabilizer G (a (i+1))=(H (j i)).map (MulAut.conj (t i)).toMonoidHom)
    (ok:LiftProducts m H π K (3*n) (slotCost m r t n)) : Preserves π a r n := by
  classical
  intro h mem killed
  have can (i:ℕ):∃u:H (j i),i<n→MulAut.conj (t i) u.val=h i := by
    by_cases hi:i<n
    · obtain ⟨x,hx,hg⟩:=(fix i hi) ▸ (mem i hi)
      exact ⟨⟨x,hx⟩,fun _=>hg⟩
    · exact ⟨1,fun goal=>(hi goal).elim⟩
  choose b hb using can
  have code (k:ℕ) (hk:k≤n):partialProduct (fun i=>r i*MulAut.conj (t i) (b i).val) k=partialProduct (fun i=>r i*h i) k := by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [partialProduct,partialProduct,ih (by omega),hb k (by omega)]
  obtain ⟨z,parts,end_⟩:=ok (encode j r t b n) (encoded_length j r t b n).le (price m j r t b n).le (by
    rw [value,code n le_rfl]; exact killed)
  obtain ⟨v,eq,prod⟩:=decode π K j r t b n z parts
  refine ⟨fun i=>MulAut.conj (t i) (v i).val,?_,prod.trans end_⟩
  intro i hi
  refine ⟨(fix i hi).symm ▸ ⟨(v i).val,(v i).property,rfl⟩,?_⟩
  rw [←hb i hi]
  change π (t i*(v i).val*(t i)⁻¹)=π (t i*(b i).val*(t i)⁻¹)
  simp only [map_mul,eq i hi]

omit [Fintype I] in
theorem transporters_of_products [MulAction G V] {m:Marking ev} {f:Filling F K bad}
    (a:ℕ→V) (r t:ℕ→G) (j:ℕ→I) (n:ℕ)
    (fix:∀i,i<n→MulAction.stabilizer G (a (i+1))=(H (j i)).map (MulAut.conj (t i)).toMonoidHom)
    (ok:ProductsPreserved m F f (slotCost m r t n)) : Preserves (QuotientGroup.mk' f.kernel) a r n :=
  transporters_of_lifts _ K a r t j n fix (fun s _ cost h=>ok s cost ((QuotientGroup.eq_one_iff _).mp h))

end WellNestedWordProblem.CubicalGeometry.LinkProducts
#print axioms WellNestedWordProblem.CubicalGeometry.LinkProducts.transporters_of_products
