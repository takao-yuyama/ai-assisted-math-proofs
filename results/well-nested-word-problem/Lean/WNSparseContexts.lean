import WNPlaneContexts
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort

/-! For a sorted word split into pieces, at most one piece can straddle
a fixed letter. When a new occurrence of that letter lies between pieces,
no piece can straddle it. This bounds the support of a pump by two
extreme letters per component, without normal forms for substitutions. -/
namespace WellNestedWordProblem.SparseContexts
open WellNestedMCFG WNPlane.Contexts
variable {T N A : Type} [LinearOrder T]

def Cross (a : T) (w : List T) := (∃ x∈w, x<a) ∧ (∃ y∈w, a<y)

noncomputable def score (a : T) (w : List T) : Nat := by
  classical exact if Cross a w then 1 else 0

private theorem score_bound (a : T) (w : List T) : score a w ≤ 1 := by
  classical simp only [score]; split <;> decide

private theorem score_mono (a : T) {u v : List T} (h : ∀ t∈u, t∈v) : score a u ≤ score a v := by
  classical
  have lift : Cross a u → Cross a v := by
    rintro ⟨⟨x,hx,xl⟩,⟨y,hy,yl⟩⟩
    exact ⟨⟨x,h x hx,xl⟩,⟨y,h y hy,yl⟩⟩
  unfold score
  split_ifs <;> simp_all

private theorem score_append (a : T) {u v : List T} (sorted : (u++v).Pairwise (· ≤ ·)) :
    score a u + score a v ≤ score a (u++v) := by
  classical
  by_cases cu : Cross a u
  · have cv : ¬Cross a v := by
      rintro ⟨⟨x,hx,xl⟩,_⟩
      obtain ⟨y,hy,yg⟩ := cu.2
      exact (not_lt_of_ge ((List.pairwise_append.mp sorted).2.2 _ hy _ hx)) (xl.trans yg)
    simpa [score,cv] using score_mono a (u:=u) (v:=u++v) (fun t ht => List.mem_append_left v ht)
  · simpa [score,cu] using score_mono a (u:=v) (v:=u++v) (fun t ht => List.mem_append_right u ht)

private theorem stacked_score (a : T) (parts : List (List T)) (sorted : parts.flatten.Pairwise (· ≤ ·)) :
    MCFG.value (score a) parts ≤ score a parts.flatten := by
  induction parts with
  | nil => simp
  | cons w parts ih =>
    rw [List.flatten_cons] at sorted ⊢
    exact (Nat.add_le_add_left (ih (List.pairwise_append.mp sorted).2.1) _).trans (score_append a sorted)

private theorem score_nil (a : T) : score a [] = 0 := by simp [score,Cross]

private theorem new_letter (a : T) (l r : List (List T))
    (sorted : (l.flatten ++ [a] ++ r.flatten).Pairwise (· ≤ ·)) :
    MCFG.value (score a) (l++[a]::r)=0 := by
  classical
  have pre := (List.pairwise_append.mp sorted).1
  have post := (List.pairwise_append.mp sorted).2.2
  have before : ¬ Cross a l.flatten := by
    rintro ⟨_,⟨x,hx,ax⟩⟩
    exact (not_lt_of_ge ((List.pairwise_append.mp pre).2.2 _ hx _ (by simp))) ax
  have after : ¬ Cross a r.flatten := by
    rintro ⟨⟨x,hx,xa⟩,_⟩
    exact (not_lt_of_ge (post a (by simp) _ hx)) xa
  have L := stacked_score a l (List.pairwise_append.mp pre).1
  have R := stacked_score a r (List.pairwise_append.mp sorted).2.1
  simp [score,before,after] at L R
  rw [MCFG.value_append,MCFG.value_cons]
  have single : score a [a]=0 := by simp [score,Cross]
  omega

private theorem placement {G : Grammar T N} {c d : N} (F : Ctx G c d) (ws : Tuple T)
    (len : ws.length=G.arity c) (a : T) :
    MCFG.value (fun row => MCFG.value (score a) (row.map (block (fun t => [t]) ws))) F.terms =
      MCFG.value (score a) ws := by
  let v (i : Nat) := score a (ws.getD i [])
  have atom (s : T ⊕ Nat) : score a (block (fun t => [t]) ws s) = vweight v s := by
    cases s with
    | inl t => simp [block,vweight,score,Cross]; grind
    | inr i => rfl
  have h := F.conserved v
  rw [←len] at h
  have right := congrArg (MCFG.value (score a)) (MCFG.map_getD_range ws [])
  simpa [MCFG.value,size,v,atom,List.map_map,Function.comp_def] using h.trans
    (show MCFG.value v (List.range ws.length)=MCFG.value (score a) ws by simpa [v,MCFG.value,List.map_map,Function.comp_def] using right)

private theorem value_mono {B : Type} (l : List B) {f g : B→Nat} (h : ∀ r∈l, f r ≤ g r) :
    MCFG.value f l ≤ MCFG.value g l := by
  induction l with
  | nil => rfl
  | cons r l ih => exact Nat.add_le_add (h r (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem term_eq_of_total (l : List A) {f g : A→Nat} (le : ∀ x∈l, f x≤g x)
    (eq : MCFG.value f l=MCFG.value g l) (r : A) (hr : r∈l) : f r=g r := by
  induction l with
  | nil => cases hr
  | cons u us ih =>
    have head := le u (by simp)
    have tail := value_mono us (fun x hx => le x (by simp [hx]))
    simp only [MCFG.value_cons] at eq
    rcases List.mem_cons.mp hr with rfl|mem
    · omega
    · exact ih (fun x hx => le x (by simp [hx])) (by omega) mem

private theorem component_bound (a : T) (ws : Tuple T) : MCFG.value (score a) ws ≤ ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [Nat.add_comm] using Nat.add_le_add (score_bound a w) ih

private noncomputable def edges (w : List T) : Finset T := by
  classical
  exact if h : w.toFinset.Nonempty then {w.toFinset.min' h, w.toFinset.max' h} else ∅

private theorem edge_card (w : List T) : (edges w).card ≤ 2 := by
  classical
  unfold edges
  split
  · exact (Finset.card_insert_le ..).trans (by simp)
  · simp

private theorem inside {w : List T} {a : T} (hw : a∈w) (out : a∉edges w) : Cross a w := by
  classical
  have h : w.toFinset.Nonempty := ⟨a,List.mem_toFinset.mpr hw⟩
  have e := List.mem_toFinset.mpr hw
  have lo := w.toFinset.min'_le _ e
  have hi := w.toFinset.le_max' _ e
  simp [edges,h] at out
  exact ⟨⟨_,List.mem_toFinset.mp (w.toFinset.min'_mem h),lt_of_le_of_ne lo (Ne.symm out.1)⟩,
    ⟨_,List.mem_toFinset.mp (w.toFinset.max'_mem h),lt_of_le_of_ne hi out.2⟩⟩

private noncomputable def allEdges : List (List T) → Finset T
  | [] => ∅
  | w::ws => edges w ∪ allEdges ws

private theorem all_card (ws : Tuple T) : (allEdges ws).card ≤ 2*ws.length := by
  induction ws with
  | nil => simp [allEdges]
  | cons w ws ih =>
    exact (Finset.card_union_le ..).trans
      ((Nat.add_le_add (edge_card w) ih).trans_eq (by simp [Nat.mul_succ,Nat.add_comm]))

private theorem edge_subset (r : List T) (ws : Tuple T) (hr : r∈ws) : edges r ⊆ allEdges ws := by
  induction ws with
  | nil => cases hr
  | cons w ws ih =>
    rcases List.mem_cons.mp hr with rfl|h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

theorem step_mono {G : Grammar T N} {c d : N} (F : Ctx G c d) (ws : Tuple T)
    (len : ws.length=G.arity c) (sorted : ∀ w∈plug F.terms ws, w.Pairwise (· ≤ ·)) (a : T) :
    MCFG.value (score a) ws ≤ MCFG.value (score a) (plug F.terms ws) := by
  rw [←placement F ws len a]
  let expand := block (fun t => [t]) ws
  have mono (r : List (T ⊕ Nat)) (hr : r ∈ F.terms) :
      MCFG.value (score a) (r.map expand) ≤ score a (r.flatMap expand) :=
    stacked_score _ _ (sorted _ (List.mem_map_of_mem hr))
  simpa [MCFG.value,plug,mapWords,expand,List.map_map,Function.comp_def] using value_mono F.terms mono

private theorem same_step {G : Grammar T N} {c d : N} (F : Ctx G c d) (ws : Tuple T)
    (len : ws.length=G.arity c) (sorted : ∀ w∈plug F.terms ws, w.Pairwise (· ≤ ·)) (a : T)
    (eq : MCFG.value (score a) ws = MCFG.value (score a) (plug F.terms ws))
    (lit : Sum.inl a ∈ F.terms.flatten) : a ∈ allEdges (plug F.terms ws) := by
  classical
  let expand := block (fun t => [t]) ws
  let old (r : List (T⊕Nat)) := MCFG.value (score a) (r.map expand)
  let new (r : List (T⊕Nat)) := score a (r.flatMap expand)
  have mono (r : List (T ⊕ Nat)) (hr : r ∈ F.terms) : old r ≤ new r :=
    stacked_score _ _ (sorted _ (List.mem_map_of_mem hr))
  have totals : MCFG.value old F.terms=MCFG.value new F.terms := by
    rw [show MCFG.value old F.terms=MCFG.value (score a) ws from placement F ws len a,eq]
    simp [new,plug,mapWords,MCFG.value,expand,List.map_map,Function.comp_def]
  obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp lit
  have roweq := term_eq_of_total F.terms mono totals r hr
  have mr : r.flatMap expand ∈ plug F.terms ws := List.mem_map_of_mem hr
  obtain ⟨l,v,rfl⟩ := List.append_of_mem hit
  have sr := sorted _ mr
  have s' : ((l.map expand).flatten ++ [a] ++ (v.map expand).flatten).Pairwise (·≤·) := by
    simpa [List.flatMap_def,expand,block,List.append_assoc] using sr
  have zero : old (l++Sum.inl a::v)=0 := by
    simpa [old,expand,block] using new_letter a (l.map expand) (v.map expand) s'
  rw [zero] at roweq
  by_contra absent
  have mem : a∈(l++Sum.inl a::v).flatMap expand :=
    List.mem_flatMap.mpr ⟨Sum.inl a,hit,by simp [expand,block]⟩
  have cross := inside mem (fun h => absent (edge_subset _ _ mr h))
  change 0 = score a _ at roweq
  rw [show score a _ = 1 from by unfold score; simp only [cross,ite_true]] at roweq
  contradiction

private theorem repeating {X : Type} [Finite X] (f : Nat→X) : ∃ i j, i<j ∧ f i=f j := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases ne.lt_or_gt with h|h
  · exact ⟨i,j,h,eq⟩
  · exact ⟨j,i,h,eq.symm⟩

/-- A pump whose iterates all have sorted components adds at most twice
its arity many distinct letters. It is enough that the initial tuple and
all its iterates are defined; no bound on their lengths is used. -/
theorem pump_support [Finite T] {G : Grammar T N} {c : N} (F : Ctx G c c)
    (xs : Nat → Tuple T) (len : ∀ n, (xs n).length=G.arity c)
    (step : ∀ n, xs (n+1)=plug F.terms (xs n))
    (sorted : ∀ n w, w∈xs n → w.Pairwise (· ≤ ·)) :
    ∃ E : Finset T, E.card≤2*G.arity c ∧ ∀ a, Sum.inl a∈F.terms.flatten → a∈E := by
  classical
  let signature (i : Nat) (a : T) : Fin (G.arity c + 1) :=
    ⟨MCFG.value (score a) (xs i),by have h := component_bound a (xs i); rw [len i] at h; omega⟩
  have mono (a : T) : Monotone (fun i => MCFG.value (score a) (xs i)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact step_mono F (xs i) (len i) (fun w hw => sorted (i+1) w (step i ▸ hw)) a
  obtain ⟨i,j,less,same⟩ := repeating signature
  refine ⟨allEdges (xs (i+1)),(all_card _).trans_eq (by rw [len]),fun a h => ?_⟩
  have endEq : MCFG.value (score a) (xs i)=MCFG.value (score a) (xs j) :=
    congrArg Fin.val (congrFun same a)
  have eq : MCFG.value (score a) (xs i)=MCFG.value (score a) (xs (i+1)) := le_antisymm (mono a (Nat.le_succ i)) ((mono a less).trans_eq endEq.symm)
  rw [step i] at eq ⊢
  exact same_step F _ (len i) (fun w hw => sorted (i+1) w (step i ▸ hw)) a eq h

#print axioms pump_support
end WellNestedWordProblem.SparseContexts
