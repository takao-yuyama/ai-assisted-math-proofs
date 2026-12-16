import ThreeTreeMoments

/-! End-to-end exclusion of the standard word problem of F(a,b) × Z from finite
linear multiple context-free grammars, and hence from every finite well-nested rank. -/

namespace WellNestedWordProblem.ThreeTree
namespace Witness
open WellNestedWordProblem.ThreeTree.Scanner WellNestedWordProblem.ThreeTree.Grammar WellNestedWordProblem.WellNestedInsertion

def solid (h N : Nat) (e : Event) : Row :=
  ⟨List.replicate (level h e) true,List.replicate (amount h N e) true,List.replicate (level h e) true⟩

private theorem solid_spell (h N : Nat) (e : Event) :
    (solid h N e).tape e=(spell h N e).map (fun t => (t,true)) := by
  simp [Row.tape, solid, spell, run]

def solidRows (h N : Nat) : Rows h N ((word h N).map (fun t => (t,true))) where
  row := solid h N
  shaped e _ := by simp [solid,Row.shaped]
  tape := by
    rw [word,List.map_flatMap]
    apply flat_eq
    intro e _
    exact solid_spell h N e

private theorem count_true (n : Nat) : nsum (List.replicate n true) bit=n := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,bit] at *; omega

private theorem solid_chosen (h N : Nat) (pn : 0<N) (e : Event) :
    (eventBlock (solid h N) e).chosen=amount h N e := by
  have pos := amount_pos h pn e
  have ne : (solid h N e).core≠[] := by simp [solid]; omega
  change nsum (toBlock (solid h N e).core).bits bit=_
  rw [bits_of_nonempty ne]; exact count_true _

private theorem solid_tree (H N : Nat) (pn : 0<N) (b h : Nat) (v : Vertex) :
    (gates (solid H N) b).selectedLeaves b h v=b^h*(N*(if b=2 then 3^H else 2^H)) := by
  induction h generalizing v with
  | zero =>
    change (eventBlock (solid H N) ⟨b,v,.central⟩).chosen=_
    rw [solid_chosen H N pn]; simp [amount]
  | succ h ih =>
    rw [Gates.selectedLeaves, nsum_eq _ (fun i _ => ih (i::v)), nsum_const, List.length_range, Nat.pow_succ]
    grind

private theorem both_masses (h N : Nat) (pn : 0<N) :
    (gates (solid h N) 2).central 2 h=N*(2^h*3^h) ∧ (gates (solid h N) 3).central 3 h=N*(2^h*3^h) := by
  unfold Gates.central
  rw [solid_tree h N pn, solid_tree h N pn]
  simp only [ite_true, Nat.reduceEqDiff, ite_false]
  grind

theorem total_marks (h N : Nat) (pn : 0<N) : nsum (word h N) isCentral=2*(N*(2^h*3^h)) := by
  have C := (solidRows h N).marks pn
  have global : nsum ((word h N).map (fun t => (t,true))) markedCentral=nsum (word h N) isCentral := by
    rw [nsum_map]; apply nsum_eq; intro t _; simp [markedCentral,bit]
  rw [global] at C
  have ⟨a,b⟩ := both_masses h N pn
  change _=(gates (solid h N) 2).central 2 h+(gates (solid h N) 3).central 3 h at C
  rw [a,b] at C; omega

theorem accepted (h N : Nat) (pn : 0<N) : WordProblem (word h N) := by
  constructor
  · change MullerSchupp.FreeWordProblem.Balanced (((events 2 h [] ++ events 3 h []).flatMap (spell h N)).filterMap freeLetter)
    rw [List.flatMap_append, List.filterMap_append]
    exact .join (free_contour h N 2 h []) (free_contour h N 3 h [])
  · have C := (solidRows h N).central_score pn
    have ⟨a,b⟩ := both_masses h N pn
    change counted center 0 ((word h N).map (fun t => (t,true))) =
      (↑((gates (solid h N) 2).central 2 h) : Int)-((gates (solid h N) 3).central 3 h : Int) at C
    rw [a,b, colored_const] at C
    simpa using C

private theorem into_test {b h : Nat} (tree : b=2 ∨ b=3) {e : Event} (m : e∈events b h []) : e∈testEvents h := by
  rcases tree with rfl|rfl; exact List.mem_append_left _ m; exact List.mem_append_right _ m

private theorem bias_of (h N K : Nat) (pn : 0<N) (w : Tape) (R : Rows h N w) (b : Nat) (tree : b=2 ∨ b=3)
    (bounds : ∀ i : Int, -(K : Int)≤counted (edge i) 0 w ∧ counted (edge i) 0 w≤(K : Int)) :
    Bias (gates R.row b) b h N K := by
  constructor
  intro v i vi vh ib
  have cv := valid_cons vi ib
  have clen : (i::v).length≤h := by simp; omega
  have down := into_test tree (root_edge cv clen (by simp) .down (Or.inl rfl))
  have up := into_test tree (root_edge cv clen (by simp) .up (Or.inr rfl))
  have dl := R.block_length pn down
  have ul := R.block_length pn up
  have q := bounds (address h b (i::v))
  rw [R.edge_score pn b (i::v) down up] at q
  exact ⟨by simpa [amount,eventBlock,gates] using dl,by simpa [amount,eventBlock,gates] using ul,by omega,by omega⟩

private theorem leaf_sizes {h N w} (R : Rows h N w) (pn : 0<N) (b : Nat) (tree : b=2 ∨ b=3)
    (v : Vertex) (validV : valid b v=true) (len : v.length=h) :
    ((gates R.row b).leaf v).length=N*(if b=2 then 3^h else 2^h) := by
  have central := into_test tree (root_leaf validV len)
  exact (R.block_length pn central).trans (by simp [amount])

/-- Finite MCFG schemas with linear rules. A literal occupies its own unary slot,
as in the existing Raw grammar semantics. Ranks may be arbitrary and rules may erase. -/
def HasLinear (L : List Letter→Prop) : Prop :=
  ∃ (N : Type) (symbols : List N) (rs : List (Rule N Letter)) (start : N),
    (∀n,n∈symbols) ∧ (∀π∈rs,π.Linear) ∧ ∀w, RawLanguage rs start w ↔ L w

theorem not_multiple_context_free : ¬ HasLinear WordProblem := by
  rintro ⟨N,syms,rs,start,all,lin,language⟩
  let B := branchCap rs
  let s := 2*rankCap rs+2
  let h := heightFor (1+4*s) (4*B)
  let M := (addresses h).length
  let K := biasBound rs syms M
  let n := K+1
  have positive : 0<n := by dsimp [n]; omega
  let P := n*(2^h*3^h)
  have posP : 0<P := Nat.mul_pos positive (lattice_pos h)
  have count := total_marks h n positive
  change nsum (word h n) isCentral=2*P at count
  have deriv := (language (word h n)).mpr (accepted h n positive)
  have marks : ∀t, isCentral t≤1 := by intro t; cases t <;> decide +revert
  obtain ⟨pick⟩ := extract lin isCentral marks _ deriv (by omega)
  let paintedWord := painted pick.ctx pick.xs
  have actual : paintedWord.map Prod.fst=word h n := (unpaint pick.ctx pick.xs).trans pick.rebuild
  obtain ⟨R⟩ := decode h n paintedWord actual
  have slab := word_slab h n
  have sound (x : Word Letter) := (language x).mp
  have edgeB (i : Int) : -(K : Int)≤counted (edge i) 0 paintedWord ∧ counted (edge i) 0 paintedWord≤(K : Int) :=
    bounded_coordinate pick syms all M slab sound (edge i) (edge_unit i) (fun _ ok => wp_edge ok i 0)
  have centerB := bounded_coordinate pick syms all M slab sound center center_unit (fun _ ok => wp_center ok 0)
  change -(K : Int)≤counted center 0 paintedWord ∧ counted center 0 paintedWord≤(K : Int) at centerB
  rw [R.central_score positive] at centerB
  have cap := hole_bound pick.ctx pick.distinct pick.bounds
  have sw := painted_switches pick.ctx pick.xs
  have cuts (b : Nat) (tree : b=2 ∨ b=3) : (gates R.row b).cost b h []≤s := by
    have q := R.switches positive b tree
    change _≤walkCost false (paintedWord.map Prod.snd) false+2 at q
    change walkCost false (paintedWord.map Prod.snd) false≤_ at sw
    dsimp [s]; omega
  have good := R.marks positive
  change nsum (painted pick.ctx pick.xs) markedCentral=_ at good
  rw [marked_pick] at good
  have lower := Nat.le_trans (Nat.le_of_eq count.symm) pick.lower
  have upper := Nat.le_trans pick.upper (Nat.le_of_eq count)
  rw [good] at lower upper
  apply no_trial B s (by dsimp [B,branchCap]; omega)
  change Trial B s h
  exact ⟨n,K,by dsimp [n]; omega,gates R.row 2,gates R.row 3,
    bias_of h n K positive paintedWord R 2 (Or.inl rfl) edgeB,
    bias_of h n K positive paintedWord R 3 (Or.inr rfl) edgeB,
    fun v hv lv => by simpa using leaf_sizes R positive 2 (Or.inl rfl) v hv lv,
    fun v hv lv => by simpa using leaf_sizes R positive 3 (Or.inr rfl) v hv lv,
    cuts 2 (Or.inl rfl),cuts 3 (Or.inr rfl),by omega,by omega,
    by change P≤2*(branchCap rs)*_; omega,by change _≤P; omega⟩

theorem not_well_nested (k : Nat) : ¬ HasWellNested k WordProblem := by
  rintro ⟨N,symbols,_,rules,rank,start,all,_,_,_,wf,language⟩
  exact not_multiple_context_free ⟨N,symbols,rules,start,all,fun π hm => (wf π hm).linear,language⟩

end Witness
end WellNestedWordProblem.ThreeTree
