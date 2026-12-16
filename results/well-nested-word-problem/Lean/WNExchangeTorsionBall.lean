import WNExchangeTorsionGrowth
import WNRelativeGrowth

/-! The positive signed-word estimate implies polynomial relative growth of
every torsion subgroup, measured in the symmetric alphabet in the statement. -/
namespace WellNestedWordProblem.Exchange.TorsionBall
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.TorsionEquation
open WellNestedWordProblem.Exchange.TorsionCount WellNestedWordProblem.Exchange.TorsionGrowth PolynomialGrowth
open scoped Classical BigOperators
variable {X T G : Type} [Group G]

def product {L : Nat} (f : X → G) (z : Fin L → X) := (List.ofFn (fun i => f (z i))).prod

/-- Uniform positive-word anticoncentration for an L-fold independent product.
Each of the L coordinates ranges uniformly over the same distinct group
elements, represented by width-w words. The coefficient budget is B*w. -/
def ProductConcentration (e : T → G) (len : G → Nat) : Prop :=
  ∀ k : Nat, ∃ L : Nat, 0<L ∧ ∀ B : Nat, ∃ q C a : Nat,
    ∀ (X : Type) [Fintype X] [Nonempty X] (w : Nat) (hw : 0<w) (spell : X → Fin w → T),
    let f := fun x => value e (block hw spell x)
    Function.Injective f → ∀ P : List (Symbol G), Symbol.var false ∉ P → 0<degree P → degree P≤k →
      WellNestedWordProblem.Exchange.Positive.cost len P ≤ B*w →
      Fintype.card X * (∑ z : Fin L → X, hits (WellNestedWordProblem.Exchange.Mixed.read (product f z) P = 1))^q ≤
      C*w^a*(Fintype.card (Fin L → X))^q

private theorem get_segment (f : Nat → T) (a n j : Nat) (h : j<n) :
    (WellNestedWordProblem.Exchange.Period.segment f a n)[j]'(by simpa using h)= f (a+j) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [WellNestedWordProblem.Exchange.Period.segment]
    | succ j => simpa [WellNestedWordProblem.Exchange.Period.segment,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (a+1) j (by omega)

private theorem make_spell {w : Nat} (hw : 0<w) (W : X→List T) (len : ∀ x,(W x).length=w) :
    ∃ spell : X → Fin w → T, ∀ x, block hw spell x=W x := by
  let spell (x : X) (i : Fin w) := (W x)[i.val]'(by rw [len]; exact i.isLt)
  refine ⟨spell,fun x => ?_⟩
  apply List.ext_getElem
  · simp [block,len]
  · intro j _ hx; have jr : j<w := by simpa [len] using hx
    calc _ = spell x ⟨(0+j)%w,Nat.mod_lt _ hw⟩ := get_segment _ 0 w j jr
         _ = _ := by simp [spell,Nat.mod_eq_of_lt jr]

private theorem product_spelling {w L : Nat} (hw : 0<w) (hL : 0<L) (e : T → G)
    (spell : X → Fin w → T) : ∃ full : (Fin L → X) → Fin (L*w) → T, ∀ z,
      value e (block (Nat.mul_pos hL hw) full z) = product (fun x => value e (block hw spell x)) z := by
  let W (z : Fin L → X) := (List.ofFn (fun j => block hw spell (z j))).flatten
  have lengthW (z) : (W z).length=L*w := by simp [W,List.length_flatten,List.map_ofFn,Function.comp_def,block,List.ofFn_const]
  obtain ⟨full,shape⟩ := make_spell (Nat.mul_pos hL hw) W lengthW
  refine ⟨full,fun z => ?_⟩
  rw [shape]; simp [W,value,product,List.map_flatten,List.map_ofFn,Function.comp_def]

private theorem encode {r : Nat} (e : T → G) (unit : T) (one : e unit=1)
    (S : Set G) (symm : ∀ g, g∈S ∨ g⁻¹∈S → ∃ t, e t=g) (H : Subgroup G) :
    ∃ spell : ↥(cayleyBall S r ∩ (H:Set G)) → Fin (r+1) → T,
      ∀ x, value e (block (Nat.zero_lt_succ r) spell x) = x.val := by
  classical
  let X := (cayleyBall S r ∩ (H:Set G))
  have repr (x : X) : ∃ W : List T, W.length = r+1 ∧ value e W=x.val := by
    obtain ⟨xs,len,mem,eq⟩ := x.property.1
    let pick (g : G) := if h : ∃ t, e t = g then h.choose else unit
    have same (g : G) (h : g∈xs) : e (pick g) = g := by
      have t := symm g (mem g h)
      dsimp only [pick]; split
      · exact t.choose_spec
      · contradiction
    let W := xs.map pick ++ List.replicate (r+1-xs.length) unit
    refine ⟨W,by simp [W]; omega,?_⟩
    have map : (xs.map pick).map e = xs := by simpa [Function.comp_def] using List.map_congr_left (l:=xs) (g:=id) same
    simpa [W,value,List.map_append,map,one] using eq
  let word (x : X) := (repr x).choose
  have len (x : X) : (word x).length=r+1 := (repr x).choose_spec.1
  obtain ⟨spell,shape⟩ := make_spell (Nat.zero_lt_succ r) word len
  exact ⟨spell,fun x => by rw [shape]; exact (repr x).choose_spec.2⟩

/-- The finite generating set can be any set whose generators and inverses
have one-letter representatives. A marked identity letter supplies padding. -/
theorem relative_of_law [Finite T] [Nonempty T] (e : T → G)
    (law : WellNestedWordProblem.Exchange.TorsionRecord.TorsionRecordLaw e)
    (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length)
    (concentration : ProductConcentration e len) (unit : T) (one : e unit=1)
    (S : Set G) (finite : S.Finite) (symm : ∀ g, g∈S ∨ g⁻¹∈S → ∃ t, e t=g)
    (H : Subgroup G) (tor : IsMulTorsion H) : WNPlane.RelativePolynomial S H := by
  obtain ⟨k,n,b,d,_,bound⟩ := sample_bound_of_law e law len norm
  obtain ⟨L,hL,estimate⟩ := concentration k
  obtain ⟨q,C,a,con⟩ := estimate (d*(n*L+1))
  refine ⟨(b*((n*L)*(n*L))^k*(n*L))^q*C,((2*k+1)*q+a),fun r => ?_⟩
  let X := cayleyBall S r ∩ (H:Set G)
  let : Fintype X :=  ((finite_cayleyBall finite r).inter_of_left _).fintype
  let : Nonempty X :=  ⟨⟨1,one_mem_cayleyBall _ _,H.one_mem⟩⟩
  obtain ⟨spell,exactSpell⟩ := encode (r:=r) e unit one S symm H
  have inj : Function.Injective (fun x : X => value e (block (Nat.zero_lt_succ r) spell x)) := by
    intro x y eq; exact Subtype.ext ((exactSpell x).symm.trans (eq.trans (exactSpell y)))
  let w := r+1
  have hw : 0<w := Nat.zero_lt_succ r
  obtain ⟨full,shape⟩ := product_spelling hw hL e spell
  have inside (z : Fin L → X) : value e (block (Nat.mul_pos hL hw) full z) ∈ H := by
    rw [shape]; unfold product
    apply H.list_prod_mem
    intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    change value e (block (Nat.zero_lt_succ r) spell (z j)) ∈ H
    rw [exactSpell]; exact (z j).property.2
  have estimate := bound (Fin L→X) H tor (L*w) (Nat.mul_pos hL hw) full inside
    (Fintype.card X) q (C*w^a) (fun P pos lo hi cost => by
      simp only [shape]
      apply con X w hw spell inj P pos lo hi
      apply cost.trans
      calc d*(n*(L*w)+1) ≤ d*(n*(L*w)+w) := Nat.mul_le_mul_left _ (by omega)
           _ = d*(n*L+1)*w := by ring)
  have sz : Fintype.card X=X.ncard := by rw [←Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [←sz]
  change Fintype.card X ≤ _*w^(_+_)
  convert estimate using 1
  simp only [Nat.mul_pow,Nat.pow_add,Nat.pow_mul,pow_two,Nat.pow_one]
  ring

theorem relative [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {word | value e word=1})
    (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length)
    (concentration : ProductConcentration e len) (unit : T) (one : e unit=1)
    (S : Set G) (finite : S.Finite) (symm : ∀ g, g∈S ∨ g⁻¹∈S → ∃ t, e t=g)
    (H : Subgroup G) (tor : IsMulTorsion H) : WNPlane.RelativePolynomial S H :=
  relative_of_law e (WellNestedWordProblem.Exchange.TorsionRecord.torsion_record e wn) len norm concentration unit one S finite symm H tor

#print axioms relative
end WellNestedWordProblem.Exchange.TorsionBall
