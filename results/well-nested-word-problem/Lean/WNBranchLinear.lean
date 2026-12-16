import WNBranchCompiler

/-! Every well-nested branch layer gives an actual element of the finite-slot
substitution monoid, including layers with fewer outputs than the maximum
fan-out. Composition then evaluates the child yield in the original order. -/
namespace WellNestedWordProblem.PathCoefficients.Branch
open WellNestedMCFG WellNestedWordProblem.OrderedBranch
variable {T N G A : Type} [Group G]

def row : List (List A)→ℕ→List A
  | [],_ => []
  | p::_,0 => p
  | _::l,n+1 => row l n

private theorem row_mem {l : List (List A)} (i : ℕ) {x : A} (mem : x∈row l i) : x∈l.flatten := by
  induction l generalizing i with
  | nil => exact (List.not_mem_nil mem).elim
  | cons p l ih =>
    cases i with
    | zero => exact List.mem_append_left _ mem
    | succ n => exact List.mem_append_right _ (ih n mem)

private theorem nodup_row {l : List (List A)} (nd : l.flatten.Nodup) (i : ℕ) : (row l i).Nodup := by
  induction l generalizing i with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    have both := List.nodup_append.mp nd
    cases i with
    | zero => exact both.1
    | succ n => exact ih both.2.1 n

private theorem disjoint_rows {l : List (List A)} (nd : l.flatten.Nodup) {i j : ℕ} (ne : i≠j) :
    (row l i).Disjoint (row l j) := by
  induction l generalizing i j with
  | nil => exact fun _ hx => (List.not_mem_nil hx).elim
  | cons p l ih =>
    have both := List.nodup_append.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => exact (ne rfl).elim
      | succ j => exact fun x hx hy => both.2.2 x hx x (row_mem j hy) rfl
    | succ i =>
      cases j with
      | zero => exact fun x hx hy => both.2.2 x hy x (row_mem i hx) rfl
      | succ j => exact ih both.2.1 (fun e => ne (congrArg Nat.succ e))

private theorem filter_row (O : Tuple (T⊕ℕ)) (i : ℕ) :
    (row O i).filterMap Sum.getRight? = row (O.map (List.filterMap Sum.getRight?)) i := by
  induction O generalizing i with
  | nil => rfl
  | cons p l ih => cases i with | zero => rfl | succ n => exact ih n

def compile (ev : T→G) (k : ℕ) (O : Tuple (T⊕ℕ)) (nd : (indices O).Nodup) : Linear G (Fin k) where
  row i := Raw.compile ev k (row O i)
  linear L hL := by
    let rows := O.map (List.filterMap Sum.getRight?)
    have global : rows.flatten.Nodup := by simpa [rows,indices,List.filterMap_flatten] using nd
    have below (i : Fin k) : ((Raw.compile ev k (row O i)).slots.map Fin.val).Sublist (row rows i) := by
      rw [←filter_row]; exact Raw.compile_slots ev k (row O i)
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => List.Nodup.of_map Fin.val ((below i).nodup (nodup_row global i)),?_⟩
    apply hL.imp
    intro i j ne x hx hy
    have inrow (a : Fin k) (ha : x∈(Raw.compile ev k (row O a)).slots) :
        x.val∈row rows a := (below a).subset (List.mem_map.mpr ⟨x,ha,rfl⟩)
    exact disjoint_rows global (fun eq => ne (Fin.ext eq)) (inrow i hx) (inrow j hy)

def layerSubstitution {Γ : Grammar T N} (wn : Γ.WellNested) (p : Rule T N) (rule : p∈Γ.rules)
    (i : ℕ) (valid : i<p.body.length) (args : List (Tuple T)) (ev : T→G) (k : ℕ) : Linear G (Fin k) :=
  compile ev k (layer p i args) (by rw [layer_order wn p rule i valid]; exact List.nodup_range)

theorem layer_value {Γ : Grammar T N} (wn : Γ.WellNested) (p : Rule T N) (rule : p∈Γ.rules)
    (i : ℕ) (valid : i<p.body.length) (args : List (Tuple T)) (ev : T→G) (k : ℕ)
    (x : Fin k→G) (z : Fin k) :
    ((layerSubstitution wn p rule i valid args ev k).row z).value x =
      ((row (layer p i args) z).map (Sum.elim ev (padded k x))).prod :=
  Raw.compile_value .. 

#print axioms layer_value
end WellNestedWordProblem.PathCoefficients.Branch
