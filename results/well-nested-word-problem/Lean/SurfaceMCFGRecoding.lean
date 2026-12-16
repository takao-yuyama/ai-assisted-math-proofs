import ThreeTreeContext

/-! Arbitrary letter refinements of a finite linear multiple context-free
derivation, including components that disappear at a parent production. -/

namespace WellNestedWordProblem.SurfaceMCFG.Recoding
open WellNestedWordProblem.WellNestedInsertion (Rule Raw Slot Tuple single)

def rows (p : Rule N T) (xs : Fin p.n→Tuple M) : Tuple M :=
  fun i => (p.refs i).flatMap (fun r => xs r.1 r.2)

def mapped (f : M→T) (xs : Tuple M) : Tuple T := fun i => (xs i).map f
def emitted (f : M→List U) (xs : Tuple M) : Tuple U := fun i => (xs i).flatMap f

theorem map_rows (f : M→T) (p : Rule N T) (xs : Fin p.n→Tuple M) :
    mapped f (rows p xs)=p.eval (fun i => mapped f (xs i)) := by
  funext i; simp [mapped,rows,WellNestedWordProblem.WellNestedInsertion.Rule.eval,List.map_flatMap]

inductive Marked (rs : List (Rule N T)) (f : M→T) : Slot N T→Tuple M→Prop
  | literal (m : M) : Marked rs f (.literal (f m)) (single [m])
  | prod (p : Rule N T) (hm : p∈rs) (xs : Fin p.n→Tuple M)
      (kids : ∀i,Marked rs f (p.child i) (xs i)) : Marked rs f (.name p.head) (rows p xs)

theorem mapped_single (f : M→T) (w : List M) : mapped f (single w)=single (w.map f) := by
  funext i; cases i <;> rfl

theorem projection {rs : List (Rule N T)} {f : M→T} {s : Slot N T} {xs : Tuple M} (h : Marked rs f s xs) :
    Raw rs s (mapped f xs) := by
  induction h with
  | literal m => rw [mapped_single]; exact .literal (f m)
  | prod p hm xs _ ih => rw [map_rows]; exact .prod p hm _ ih

theorem flat_congr (l : List A) {f h : A→List B} (eq : ∀a∈l,f a=h a) :
    l.flatMap f=l.flatMap h := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.flatMap_cons,eq a (by simp),ih (fun b hb => eq b (by simp [hb]))]

private noncomputable def cutRow (args : A→List T) : List A→List M→A→List M := open Classical in
  fun row text r => match row with
  | [] => []
  | a::as => if r=a then text.take (args a).length else cutRow args as (text.drop (args a).length) r

private theorem cut_row (f : M→T) (args : A→List T) (row : List A) (nd : row.Nodup) (text : List M)
    (same : text.map f=row.flatMap args) :
    row.flatMap (cutRow args row text)=text ∧ ∀r∈row,(cutRow args row text r).map f=args r := by
  classical
  induction row generalizing text with
  | nil => exact ⟨(List.map_eq_nil_iff.mp same).symm,by simp⟩
  | cons a row ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let n := (args a).length
    have front : (text.take n).map f=args a := by rw [List.map_take,same,List.flatMap_cons,List.take_left]
    have after : (text.drop n).map f=row.flatMap args := by rw [List.map_drop,same,List.flatMap_cons,List.drop_left]
    obtain ⟨joined,hits⟩ := ih tail _ after
    have rest (r : A) (hr : r∈row) : cutRow args (a::row) text r=cutRow args row (text.drop n) r := by
      have diff : r≠a := fun eq => fresh (eq ▸ hr)
      simp [cutRow,diff,n]
    constructor
    · rw [List.flatMap_cons,flat_congr row rest,joined]
      simp [cutRow,n]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|seen
      · simpa [cutRow,n] using front
      · rw [rest r seen]; exact hits r seen

private noncomputable def repair (p : Rule N T) (args : Fin p.n→Tuple T) (ys : Tuple M) (lift : T→M)
    (v : Fin p.n×Nat) : List M := open Classical in
  if h : ∃i,v∈p.refs i then cutRow (fun r => args r.1 r.2) (p.refs h.choose) (ys h.choose) v
  else (args v.1 v.2).map lift

private theorem repair_here (p : Rule N T) (linear : p.Linear) (args : Fin p.n→Tuple T) (ys : Tuple M)
    (lift : T→M) (i : Nat) {v : Fin p.n×Nat} (mem : v∈p.refs i) :
    repair p args ys lift v=cutRow (fun r => args r.1 r.2) (p.refs i) (ys i) v := by
  have existsRow : ∃j,v∈p.refs j := ⟨i,mem⟩
  have eq : existsRow.choose=i := by
    apply Classical.byContradiction
    intro diff
    exact linear.2 _ _ diff v existsRow.choose_spec mem
  simp [repair,existsRow,eq]

theorem lift_marked {rs : List (Rule N T)} {f : M→T} (lift : T→M) (section_ : ∀t,f (lift t)=t)
    (linear : ∀p∈rs,p.Linear) {s : Slot N T} {xs : Tuple T} (h : Raw rs s xs)
    (ys : Tuple M) (same : mapped f ys=xs) : Marked rs f s ys := by
  induction h generalizing ys with
  | literal t =>
    have u := congrFun same 0
    change (ys 0).map f=[t] at u
    obtain ⟨m,at0,hm⟩ := List.map_eq_singleton_iff.mp u
    have eq : ys=single [m] := by
      funext i
      cases i with
      | zero => exact at0
      | succ i => exact List.map_eq_nil_iff.mp (congrFun same (i+1))
    rw [eq,←hm]
    exact .literal m
  | prod p hm args _ ih =>
    let q := repair p args ys lift
    let arr := fun i j => q (i,j)
    have chunks (i : Nat) := cut_row f (fun r : Fin p.n×Nat => args r.1 r.2) (p.refs i) ((linear p hm).1 i) (ys i) (congrFun same i)
    have each (i : Fin p.n) : mapped f (arr i)=args i := by
      funext j
      by_cases used : ∃k,(i,j)∈p.refs k
      · obtain ⟨k,hk⟩ := used
        change (repair p args ys lift (i,j)).map f=_
        rw [repair_here p (linear p hm) args ys lift k hk]
        exact (chunks k).2 _ hk
      · simp [mapped,arr,q,repair,used,List.map_map,Function.comp_def,section_]
    have rebuild : rows p arr=ys := by
      funext i
      change (p.refs i).flatMap (fun r => repair p args ys lift r)=ys i
      rw [flat_congr _ (fun r hr => repair_here p (linear p hm) args ys lift i hr)]
      exact (chunks i).1
    rw [←rebuild]
    exact .prod p hm arr (fun i => ih i _ (each i))

theorem root_lift {rs : List (Rule N T)} {f : M→T} (lift : T→M) (sec_ : ∀t,f (lift t)=t)
    (linear : ∀p∈rs,p.Linear) {root : N} (w : List M) (der : WellNestedWordProblem.WellNestedInsertion.RawLanguage rs root (w.map f)) :
    ∃xs,Marked rs f (.name root) xs ∧ xs 0=w := by
  obtain ⟨xs,h,eq⟩ := der
  let ys : Tuple M := fun i => if i=0 then w else (xs i).map lift
  have proj : mapped f ys=xs := by
    funext i
    cases i <;> simp [ys,mapped,eq,List.map_map,Function.comp_def,sec_]
  exact ⟨ys,lift_marked lift sec_ linear h ys proj,by simp [ys]⟩

end WellNestedWordProblem.SurfaceMCFG.Recoding
