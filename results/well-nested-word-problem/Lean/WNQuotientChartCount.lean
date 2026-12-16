import WNQuotientStreamRecovery
import WNQuotientChartLengths

/-! At bounded average row length, the full physical chart signature has
a polynomial number of possibilities per row. -/
namespace WellNestedWordProblem.Quotient.ChartCount
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.CompressedRules WellNestedWordProblem.Quotient.ChartStreams WellNestedWordProblem.Quotient.LinearPorts
  WellNestedWordProblem.Quotient.RegionWeights WellNestedWordProblem.Quotient.ChartPositions WellNestedWordProblem.Quotient.LiteralSlots
variable {N T : Type} {G : Grammar T N}

def pad (cap : Nat) (xs : List T) : Fin cap→Option T := fun i=>xs[i.val]?
theorem unpad {cap : Nat} {xs ys : List T} (x : xs.length≤cap) (y : ys.length≤cap)
    (eq : pad cap xs=pad cap ys) : xs=ys := by
  apply List.ext_getElem?
  intro i
  by_cases h : i<cap
  · exact congrFun eq ⟨i,h⟩
  · have hx : xs.length ≤ i := by omega
    have hy : ys.length ≤ i := by omega
    rw [List.getElem?_eq_none hx,List.getElem?_eq_none hy]

abbrev Code (N : Type) (n p w k B : Nat) :=
  (Fin ((3*(p+1))*n)→Option (Option N)) ×
  (Fin (((B+5)*(p+1))*n)→Option (Option (SymbolCode k B))) ×
  WellNestedWordProblem.Quotient.LengthRecord.Code n (2*k*(p+1)) w

def base [Fintype N] (p w k B : Nat) :=
  ((Fintype.card N+2)^(3*(p+1))) *
  (((WellNestedWordProblem.Quotient.SketchCode.alphabet k B).length+3)^((B+5)*(p+1))) *
  ((w+2)^(2*k*(p+1)+1))

theorem cardinal [Fintype N] (n p w k B : Nat) :
    Fintype.card (Code N n p w k B)=(base (N:=N) p w k B)^n := by
  simp [Code,base,SymbolCode,WellNestedWordProblem.Quotient.LengthRecord.cardinal,pow_mul,mul_pow,Nat.add_assoc,Nat.mul_assoc]

noncomputable def encode (c : Cut G) (n p w k B : Nat) (pos : 0<w) : Code N n p w k B :=
  let rs := pieces (enclose c)
  (pad _ (names rs),pad _ (routes k B rs),WellNestedWordProblem.Quotient.LengthRecord.encode _ _ _ pos (WellNestedWordProblem.Quotient.ChartLengths.lengths c))

structure Bound (k B n p w : Nat) (c : Cut G) : Prop where
  names : (WellNestedWordProblem.Quotient.ChartStreams.names (pieces (enclose c))).length≤(3*(p+1))*n
  routes : (WellNestedWordProblem.Quotient.ChartStreams.routes k B (pieces (enclose c))).length≤((B+5)*(p+1))*n
  entries : (WellNestedWordProblem.Quotient.ChartLengths.lengths c).length≤(2*k*(p+1))*n
  total : (WellNestedWordProblem.Quotient.ChartLengths.lengths c).sum≤w*n

theorem bound {f : T→Nat} {n p w k B M U : Nat} {c : Cut G}
    (s : State f M U c) (packed : ∀r∈pieces (enclose c),Packed k B r)
    (rank : ∀A,G.arity A≤k) (pos : 0<M) (npos : 0<n)
    (marks : MCFG.value f (output c.top).flatten≤p*n) (letters : (output c.top).flatten.length≤w*n) :
    Bound k B n p w c := by
  have cost (ps : List (Piece G)) (pos' : ∀r∈ps,0<weight f r) : ps.length≤MCFG.value (weight f) ps := by
    induction ps with
    | nil => simp
    | cons r rs ih =>
      have top := pos' r (by simp)
      have tail := ih (fun p hp=>pos' p (by simp [hp]))
      simp only [MCFG.value_cons,List.length_cons]; omega
  have small := cost (forest c.children) (fun r h=>pos.trans_le (s.below r h).1)
  have total := s.conservation f
  change _+MCFG.value (weight f) (forest c.children)=_ at total
  have cap : 1+MCFG.value f (output c.top).flatten≤(p+1)*n := by rw [Nat.succ_mul]; omega
  have nodes : (pieces (enclose c)).length≤(p+1)*n := by
    change (c.top::forest c.children).length≤_; simp only [List.length_cons]; omega
  have h := charts_bound packed
  exact ⟨h.1.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 3 nodes),
    h.2.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (B+5) nodes),
    (WellNestedWordProblem.Quotient.ChartLengths.count rank c s pos).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*k) cap),
    (WellNestedWordProblem.Quotient.ChartLengths.total c s).le.trans letters⟩

theorem recover {c d : Cut G} {n p w k B : Nat} (pos : 0<w)
    (bc : Bound k B n p w c) (bd : Bound k B n p w d)
    (cl : ∀r∈pieces (enclose c),Linear r ∧ Packed k B r)
    (dl : ∀r∈pieces (enclose d),Linear r ∧ Packed k B r)
    (eq : encode c n p w k B pos=encode d n p w k B pos) : Same (enclose c) (enclose d) := by
  obtain ⟨hd,tail⟩ := Prod.mk.inj eq
  obtain ⟨rt,lt⟩ := Prod.mk.inj tail
  apply WellNestedWordProblem.Quotient.StreamRecovery.same (sealed c) (sealed d)
  exact WellNestedWordProblem.Quotient.StreamRecovery.rows cl dl (unpad bc.names bd.names hd) (unpad bc.routes bd.routes rt)
    (WellNestedWordProblem.Quotient.LengthRecord.inject pos bc.entries bd.entries bc.total bd.total lt)

#print axioms cardinal
#print axioms bound
#print axioms recover
end WellNestedWordProblem.Quotient.ChartCount
