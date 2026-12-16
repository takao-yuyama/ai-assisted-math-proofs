import WNExchangeOrderedTree
import WNExchangeSpelledExpansion
import WNExchangeEraseMarkers

/-! Concrete tree, column count and literal grammar record for an arbitrary
common-sign family of normalized all-subproduct equations. -/
namespace WellNestedWordProblem.Exchange.CompiledExpansion
open WellNestedWordProblem.Exchange.SpelledExpansion WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.Exchange.RowOrder WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.PhysicalCut
open WellNestedWordProblem.Exchange.Word (value)
open WellNestedWordProblem.Exchange.PackedTree (fill)
variable {G T I C : Type} [Group G] {d : Nat}

def residual (f : Fin d→G) (sign : Fin d→Bool) (x : G) :=
  ((List.finRange d).map (fun j => conjugate (f j) (signed (sign j) x))).prod

theorem subproduct_diagonal (f : Fin d→G) (sign : Fin d→Bool) (pre row post : List G) (u v : G)
    (left : u∈pre) (right : v∈post)
    (ok : ∀ t : List G,t.Sublist (pre++row++post) → t.prod*residual f sign t.prod=1) :
    (Op.mk u v f sign).apply (fun _ => row.prod)=row.prod := by
  have sub := (List.singleton_sublist.mpr left).append (List.Sublist.refl row) |>.append (List.singleton_sublist.mpr right)
  apply diagonal
  simpa [residual,mul_assoc] using ok (([u]++row)++[v]) sub

theorem uniform (row : G) (o : List (Fin d)→Op d G) (tree : Tree d I)
    (eq : ∀ p, (o p).apply (fun _ => row)=row) : evaluate o (fun _ => row) tree=row := by
  induction tree generalizing o with
  | leaf => rfl
  | node f ih =>
    have sub (j : Fin d) := ih j (fun p => o (j::p)) (fun p => eq (j::p))
    exact (congrArg (Op.apply (o [])) (funext sub)).trans (eq [])

theorem accepted (e : T→G) (cols : List C) (g : C→G) (f : Fin d→G) (sign : Fin d→Bool)
    (tree : Tree d I) (u v : List (Fin d)→G) (pre post : List G) (left : ∀ p,u p∈pre) (right : ∀ p,v p∈post)
    (ok : ∀ t : List G,t.Sublist (pre++cols.map g++post) → t.prod*residual f sign t.prod=1)
    (code : I→Bool→C→Nat) (cells : Nat→List T) (spells : Slot d I×Bool→List T) (tail : List T)
    (aux : ∀ p,(∀ i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (spells p)=signed p.2
      (supply (fun a => Op.mk (u a) (v a) f sign) (fun _ => (cols.map g).prod) p.1))
    (exterior : WellNestedWordProblem.Exchange.Word.value e tail=residual f sign (cols.map g).prod)
    (cell : ∀ i b c,c∈cols → WellNestedWordProblem.Exchange.Word.value e (cells (code i b c))=signed b (g c)) :
    WellNestedWordProblem.Exchange.Word.value e (fill (constants spells tail) cells (context cols code (emit (fun _ => sign) tree)))=1 := by
  let o (p : List (Fin d)) := Op.mk (u p) (v p) f sign
  have root := evaluate_context e cols g code cells o tree spells tail aux cell
  rw [uniform _ o tree (fun p => subproduct_diagonal f sign pre (cols.map g) post _ _ (left p) (right p) ok),exterior] at root
  exact root.trans (ok (cols.map g) ((List.sublist_append_right pre (cols.map g)).trans (List.sublist_append_left _ post)))

/-- Choose a sufficiently wide concrete grid from just the grammar and the
number of signed residual occurrences (at least two). -/
theorem grid [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sign : Fin d→Bool) :
    ∃ (s m k D : Nat) (tree : Tree d (Fin (s+1))) (order : Fin (s+1)→List (Fin m)),
    0<m ∧ (∀ r,Within (.leaf r) tree) ∧ rows (emit (fun _ => sign) tree)=List.finRange (s+1) ∧
    physical (List.finRange m) (emit (fun _ => sign) tree)=WellNestedWordProblem.Exchange.Cells.route (List.finRange (s+1)) order ∧
    ∀ {n : Nat} (I : Type) [Fintype I] (code : Fin (s+1)→Bool→Fin m→Nat)
    (spell : I→Slot d (Fin (s+1))×Bool→List T) (tail : I→List T) (cell : I→Nat→List T)
    (weight : I→ℝ), (∀ x,0≤weight x) → 0<∑x,weight x →
    (∀ x y p,(spell x p).length=(spell y p).length) → (∀ x y,(tail x).length=(tail y).length) →
    (∀ x y j,(cell x j).length=(cell y j).length) →
    let ctx := context (List.finRange m) code (emit (fun _ => sign) tree)
    let lit := fun x => constants (spell x) (tail x)
    (∀ x,(fill (lit x) (cell x) ctx).length=n) → (∀ x,WellNestedWordProblem.Exchange.Word.value e (fill (lit x) (cell x) ctx)=1) →
    let N := (s+1)*m+n
    Nonempty (Certificate e mark ctx lit cell tree (WellNestedWordProblem.Exchange.Cells.route (List.finRange (s+1)) order) weight
      (D*((N+1)*((k+1)*(((k+1)*((N+1)*(N+1))+1)^k))))) := by
  obtain ⟨k,B,D,hk,hB,main⟩ := WellNestedWordProblem.Exchange.PhysicalCut.from_words e mark one wn
  obtain ⟨s,t,hr,vis,uniq⟩ := WellNestedWordProblem.Exchange.FullTree.full_grid d (2*k) hd
  obtain ⟨tree,all,ordered⟩ := WellNestedWordProblem.Exchange.OrderedTree.ordered s d (fun _ => sign) t vis uniq
  let m := 4*B*k+4*k+2
  let rowword := emit (fun _ => sign) tree
  have nd : (rows rowword).Nodup := ordered ▸ List.nodup_finRange _
  obtain ⟨orient,aligned⟩ := layout (List.finRange m) rowword nd
  let ord (r : Fin (s+1)) := WellNestedWordProblem.Exchange.RowOrder.order (orient r) (List.finRange m)
  have perms (r) : (ord r).Perm (List.finRange m) := by cases h : orient r <;> simp [ord,WellNestedWordProblem.Exchange.RowOrder.order,h]
  have lo : 2*B*(2*k*(s+1))<(s+1)*m := by
    rw [show 2*B*(2*k*(s+1))=(4*B*k)*(s+1) by ring,Nat.mul_comm (s+1) m]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (by omega)
  have hi : 2*(2*k*(s+1))<(s+1)*m := by
    rw [show 2*(2*k*(s+1))=(4*k)*(s+1) by ring,Nat.mul_comm (s+1) m]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (by omega)
  have hm : 2≤m := by dsimp [m]; omega
  have many : 2≤(s+1)*m := hm.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨s,m,k,D,tree,ord,by omega,all,ordered,?_,?_⟩
  · simpa only [rowword,ordered,ord] using aligned
  · intro n I _ code spell tail cell weight pos prob sized back widths ctx lit len null
    apply main (n:=n) tree all ord perms hr lo hi many I (Fixed d (Fin (s+1))) ctx lit cell weight pos prob
    · simp only [ctx,count,ordered,List.length_finRange]
    · intro x y a; cases a with | none => exact back x y | some p => exact sized x y p
    · exact widths
    · exact len
    · exact null

#print axioms accepted
#print axioms grid
end WellNestedWordProblem.Exchange.CompiledExpansion
