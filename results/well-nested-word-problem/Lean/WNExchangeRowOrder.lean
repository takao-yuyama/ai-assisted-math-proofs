import WNExchangeFullTree
import WNExchangeCells
import Mathlib.Data.List.Perm.Basic

/-! The signed expansion visits each physical row exactly once. Its
orientation gives that row's left-to-right order of columns. -/
namespace WellNestedWordProblem.Exchange.RowOrder
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.FullTree WellNestedWordProblem.Exchange.Minority
variable {I C : Type} {d : Nat}

def rowPart (p : Slot d I × Bool) : List (I×Bool) :=
  match p.1 with
  | .row i => [(i,p.2)]
  | _ => []

def occurrences (w : Word (Slot d I)) := w.flatMap rowPart
def rows (w : Word (Slot d I)) := (occurrences w).map Prod.fst

private theorem cons_rows (p : Slot d I × Bool) (w : Word (Slot d I)) :
    rows (p::w)=(rowPart p).map Prod.fst ++ rows w := by simp [rows,occurrences]

@[simp] theorem app_rows (u v : Word (Slot d I)) : rows (u++v)=rows u++rows v := by simp [rows,occurrences]
@[simp] theorem flat_rows {J : Type} (js : List J) (f : J→Word (Slot d I)) :
    rows (js.flatMap f) = js.flatMap (fun j => rows (f j)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [ih]

@[simp] theorem inv_rows (u : Word (Slot d I)) : rows (inverse u)=(rows u).reverse := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    have eq : inverse (p::u)=inverse u++[(p.1,!p.2)] := by simp [inverse]
    rw [eq,app_rows,ih,cons_rows p u,List.reverse_append]
    congr 1
    rcases p with ⟨p,b⟩; cases p <;> rfl

@[simp] theorem descend_rows (j : Fin d) (u : Word (Slot d I)) :
    rows (rename (descend j) u)=rows u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    change rows ((descend j p.1,p.2)::rename (descend j) u)=rows (p::u)
    rw [cons_rows,cons_rows,ih]
    rcases p with ⟨p,b⟩; cases p <;> rfl

theorem sign_perm (b : Bool) (u : Word (Slot d I)) : (rows (sign b u)).Perm (rows u) := by
  cases b <;> simp [sign]

theorem emit_perm (s : List (Fin d)→Fin d→Bool) (t : Tree d I) : (rows (emit s t)).Perm (leaves t) := by
  induction t generalizing s with
  | leaf i => exact .refl _
  | node f ih =>
    have aux (j : Fin d) := sign_perm (s [] j) (atom (.left []) ++
      rename (descend j) (emit (fun p => s (j::p)) (f j)) ++ atom (.right []))
    simp only [app_rows,descend_rows] at aux
    simp only [emit,inv_rows,app_rows,flat_rows,leaves,List.reverse_perm']
    change ((List.finRange d).flatMap _ ++ []).Perm _
    rw [List.append_nil]
    apply List.Perm.flatMap_left
    intro j _
    simpa [rows,occurrences,rowPart,atom] using (aux j).trans (by simpa [rows,occurrences,rowPart,atom] using ih j (fun p => s (j::p)))

theorem leaf_mem {t : Tree d I} {r : I} (v : Within (.leaf r) t) : r ∈ leaves t := by
  generalize hr : Tree.leaf r = x at v
  induction v with
  | root => cases hr; simp [leaves]
  | child j _ ih => exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,ih⟩

def order (b : Bool) (cols : List C) := if b then cols else cols.reverse

def physical (cols : List C) (w : Word (Slot d I)) : List (I×C) :=
  (occurrences w).flatMap (fun p => (order p.2 cols).map (fun c => (p.1,c)))

/-- Read the orientation of a row at its unique physical occurrence. -/
theorem layout [DecidableEq I] (cols : List C) (w : Word (Slot d I)) (nd : (rows w).Nodup) :
    ∃ orient : I→Bool, physical cols w=WellNestedWordProblem.Exchange.Cells.route (rows w) (fun i => order (orient i) cols) := by
  unfold rows at nd
  unfold physical rows WellNestedWordProblem.Exchange.Cells.route
  generalize occurrences w = ps at *
  change (ps.map Prod.fst).Nodup at nd
  induction ps with
  | nil => exact ⟨fun _ => true,rfl⟩
  | cons p ps ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨f,hf⟩ := ih rest
    let g (i : I) := if i=p.1 then p.2 else f i
    refine ⟨g,?_⟩
    simp only [List.flatMap_cons,List.map_cons,g]
    congr 1
    rw [hf]
    apply List.flatMap_congr
    intro a ha
    have ne : a≠p.1 := fun eq => fresh (eq ▸ ha)
    simp [ne]

#print axioms emit_perm
#print axioms layout
end WellNestedWordProblem.Exchange.RowOrder
