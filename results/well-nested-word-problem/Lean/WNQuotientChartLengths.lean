import WNQuotientLiteralSlots
import WNQuotientLengthRecord

/-! All literal-slot lengths of a derivation are recorded in one list.
Its sum is the physical word length, while its number of entries is
controlled by the marks, the arity bound, and the tree edge identity. -/
namespace WellNestedWordProblem.Quotient.ChartLengths
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionPartition WellNestedWordProblem.Quotient.RegionTree
  WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.ManyRegions WellNestedWordProblem.Quotient.RegionWeights
variable {N T : Type} {G : Grammar T N}

def lengths (c : Cut G) := (pieces (enclose c)).flatMap (fun r => (slots r).map List.length)

private theorem sum_over {X Y : Type} (f : Y→Nat) (xs : List X) (g : X→List Y) :
    MCFG.value f (xs.flatMap g)=MCFG.value (fun x => MCFG.value f (g x)) xs := by
  induction xs with | nil => rfl | cons a xs ih => simp only [List.flatMap_cons,MCFG.value_append,MCFG.value_cons,ih]

private theorem ones (w : List T) : MCFG.value (fun _ => 1) w=w.length := by simp [MCFG.value,List.map_const']

private theorem slots_sum (p : Piece G) : ((slots p).map List.length).sum=weight (fun _ => 1) p := by
  rw [←slots_weight,ones,List.length_flatten]

theorem total (c : Cut G) (s : State f M U c) : (lengths c).sum=(output c.top).flatten.length := by
  have eq := s.conservation (fun _ => 1)
  rw [ones] at eq
  change weight _ c.top+MCFG.value (weight (fun _ => 1)) (forest c.children)=_ at eq
  have rewrite_ (ps : List (Piece G)) :
      (ps.flatMap (fun r => (slots r).map List.length)).sum=MCFG.value (weight (fun _ => 1)) ps := by
    induction ps with | nil => rfl | cons a as ih => simp [slots_sum,ih]
  rw [lengths,rewrite_]; exact eq

private theorem port_upper {k : Nat} (rank : ∀A,G.arity A≤k) (ps : List (Piece G)) (linear : ∀p∈ps,Linear p) :
    MCFG.value (fun p => (slots p).length) ps≤k*ps.length+k*MCFG.value holes ps := by
  have cap (xs : List N) : MCFG.value G.arity xs≤k*xs.length := by
    induction xs with | nil => simp | cons a as ih => simp only [MCFG.value_cons,List.length_cons,Nat.mul_succ]; have := rank a; omega
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have t := ih (fun q h=>linear q (by simp [h]))
    have s := p.sound.1.trans_le (rank p.root)
    have v := (budget_of_linear (linear p (by simp))).trans (cap p.ports)
    simp only [holes,slots_length,List.length_cons,MCFG.value_cons,Nat.mul_add,Nat.mul_succ] at t ⊢
    omega

theorem count {k : Nat} (rank : ∀A,G.arity A≤k) (c : Cut G) (s : State f M U c) (pos : 0<M) :
    (lengths c).length≤2*k*(1+MCFG.value f (output c.top).flatten) := by
  let tree := enclose c
  have sz := port_upper rank (pieces tree) s.portLinearity
  have edges_ := edges (sealed c)
  have cost (ws : List (Piece G)) (has : ∀p∈ws,0<weight f p) : ws.length≤MCFG.value (weight f) ws := by
    induction ws with
    | nil => simp
    | cons p ps ih =>
      have head := has p (by simp)
      have tail := ih (fun q h => has q (by simp [h]))
      simp only [MCFG.value_cons,List.length_cons]; omega
  have lower := cost (forest c.children) (fun p h => pos.trans_le (s.below p h).1)
  have conserve := s.conservation f
  change _+MCFG.value (weight f) (forest c.children)=_ at conserve
  have bound : (pieces tree).length≤1+MCFG.value f (output c.top).flatten := by
    change (c.top::forest c.children).length≤_; simp only [List.length_cons]; omega
  have shorter : MCFG.value holes (pieces tree)≤(pieces tree).length := Nat.le_of_lt (Nat.lt_of_succ_le edges_.le)
  calc (lengths c).length = MCFG.value (fun p => (slots p).length) (pieces tree) := by simp [lengths,List.length_flatMap,MCFG.value,tree]
    _ ≤ k*(pieces tree).length+k*MCFG.value holes (pieces tree) := sz
    _ ≤ k*(1+MCFG.value f (output c.top).flatten)+k*(1+MCFG.value f (output c.top).flatten) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ bound) (Nat.mul_le_mul_left _ (shorter.trans bound))
    _ = _ := by ring

#print axioms total
#print axioms count
end WellNestedWordProblem.Quotient.ChartLengths
