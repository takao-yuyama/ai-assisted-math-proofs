import WNPlaneSyllableSpans
import WNPlanePumpFiber

/-! Finite bounds on equal-width paths after repeated annotated names
have been removed. The bounds are independent of the ambient state set. -/
namespace WNPlane.SyllableSpans
variable {N A B : Type}
abbrev Ann (N : Type) := N × List Span

private def cart (x : List A) (y : List B) := x.flatMap (fun a => y.map (fun b => (a,b)))
private theorem cart_length (x : List A) (y : List B) : (cart x y).length=x.length*y.length := by
  induction x with
  | nil => simp [cart]
  | cons a x ih => change (y.map (fun b => (a,b)) ++ cart x y).length=_; simp [ih,Nat.succ_mul,Nat.add_comm]
private theorem cart_mem {a : A} {b : B} {x : List A} {y : List B} (hx : a∈x) (hy : b∈y) :
    (a,b)∈cart x y := List.mem_flatMap.mpr ⟨a,hx,List.mem_map.mpr ⟨b,hy,rfl⟩⟩

def wordCap (letters : ℕ) : ℕ→ℕ
  | 0 => 1
  | k+1 => 1+letters*wordCap letters k
private theorem lists_size (x : List A) (k : ℕ) : (Contexts.lists x k).length=wordCap x.length k := by
  have flat (l : List A) (ws : List (List A)) :
      (l.flatMap (fun a => ws.map (List.cons a))).length=l.length*ws.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  induction k with
  | zero => rfl
  | succ k ih => simp [Contexts.lists,wordCap,flat,ih,Nat.add_comm]

private theorem cap_mono {a b : ℕ} (h : a≤b) (k : ℕ) : wordCap a k≤wordCap b k := by
  induction k with | zero => rfl | succ k ih => exact Nat.add_le_add_left (Nat.mul_le_mul h ih) _

def endpoints (xs : List Span) := xs.flatMap (fun s => [s.1,s.2])
private theorem ends_len (xs : List Span) : (endpoints xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change ((endpoints xs).length+1)+1=_
    rw [ih,List.length_cons]; omega
private theorem ends_mem {xs : List Span} {x : ℕ} (e : Ends xs x) : x∈endpoints xs := by
  obtain ⟨s,hs,h⟩ := e
  exact List.mem_flatMap.mpr ⟨s,hs,by rcases h with rfl|rfl <;> simp⟩

theorem one_palette (names : List N) (allNames : ∀n,n∈names) (k : ℕ) (p : List Span) (width : p.length≤k)
    (xs : List (Ann N)) (nd : xs.Nodup)
    (entries : ∀v∈xs,v.2.length≤k ∧ ∀s,Ends v.2 s→Ends p s) :
    xs.length≤names.length*wordCap ((2*k)*(2*k)) k := by
  classical
  let E := endpoints p
  let alph := cart E E
  let pal := cart names (Contexts.lists alph k)
  have sub : xs.toFinset⊆pal.toFinset := by
    intro x hx
    have H := entries x (List.mem_toFinset.mp hx)
    apply List.mem_toFinset.mpr
    apply cart_mem (allNames x.1)
    apply Contexts.mem_lists _ _ _ H.1
    intro s hs
    exact cart_mem (ends_mem (H.2 _ ⟨s,hs,Or.inl rfl⟩)) (ends_mem (H.2 _ ⟨s,hs,Or.inr rfl⟩))
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup nd] at le
  have palLen : pal.length=names.length*wordCap ((2*p.length)*(2*p.length)) k := by
    simp only [pal,cart_length,lists_size,alph,E,ends_len]
  rw [palLen] at le
  exact le.trans (Nat.mul_le_mul_left _ (cap_mono (Nat.mul_le_mul (by omega) (by omega)) k))

def Below (a b : Ann N) : Prop :=
  amount tick a.2≤amount tick b.2 ∧
    (amount tick a.2=amount tick b.2→∀x,Ends b.2 x→Ends a.2 x)
theorem below_trans {a b c : Ann N} (h : Below a b) (v : Below b c) : Below a c := by
  refine ⟨h.1.trans v.1,fun e x z => ?_⟩
  have ab := h.1; have bc := v.1
  exact h.2 (by omega) x (v.2 (by omega) x z)
theorem child_below {a b : Ann N} (h : Child a.2 b.2) : Below a b := ⟨h.count,h.ends⟩

private theorem rank_le (xs : List Span) : amount tick xs≤xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change tick x+amount tick xs≤_+1
    have z : tick x≤1 := by unfold tick; split <;> omega
    omega

private theorem lengths (k : ℕ) (xs : List (Ann N)) (bound : ∀x∈xs,amount tick x.2≤k) :
    ∑ i : Fin (k+1),(xs.filter (fun v => amount tick v.2=i.val)).length=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    let j : Fin (k+1) := ⟨amount tick x.2,by have := bound _ List.mem_cons_self; omega⟩
    have each (i : Fin (k+1)) : ((x::xs).filter (fun v => decide (amount tick v.2=i.val))).length=
        (if i=j then 1 else 0)+(xs.filter (fun v => decide (amount tick v.2=i.val))).length := by
      by_cases eq : i=j
      · subst i; simp [j,Nat.add_comm]
      · have ne : amount tick x.2≠i.val := fun e => eq (Fin.ext e.symm)
        simp [eq,ne]
    simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,List.length_cons]
    rw [ih (fun a h => bound a (List.mem_cons_of_mem _ h))]
    omega

theorem path_bound (names : List N) (allNames : ∀n,n∈names) (k : ℕ)
    (xs : List (Ann N)) (nd : xs.Nodup) (size : ∀v∈xs,v.2.length≤k) (pairs : xs.Pairwise Below) :
    xs.length≤(k+1)*(names.length*wordCap ((2*k)*(2*k)) k) := by
  classical
  have each (i : Fin (k+1)) :
      (xs.filter (fun v => decide (amount tick v.2=i.val))).length≤names.length*wordCap ((2*k)*(2*k)) k := by
    let ys := xs.filter (fun v => decide (amount tick v.2=i.val))
    have nd' : ys.Nodup := nd.filter _
    have pw : ys.Pairwise Below := pairs.filter _
    have mem {v} (h : v∈ys) : v∈xs ∧ amount tick v.2=i.val := by simpa [ys] using h
    change ys.length≤_
    cases eq : ys with
    | nil => simp
    | cons a l =>
      have ha : a∈ys := eq ▸ List.mem_cons_self
      rw [eq,List.pairwise_cons] at pw
      rw [←eq]
      apply one_palette names allNames k a.2 (size _ (mem ha).1) ys nd'
      intro v hv
      refine ⟨size _ (mem hv).1,?_⟩
      have both := (mem ha).2.trans (mem hv).2.symm
      rw [eq] at hv
      rcases List.mem_cons.mp hv with rfl|hl
      · exact fun _ z => z
      · exact (pw.1 v hl).2 both
  calc xs.length = ∑ i : Fin (k+1),(xs.filter (fun v => amount tick v.2=i.val)).length :=
         (lengths _ _ (fun v h => (rank_le _).trans (size _ h))).symm
       _ ≤ ∑ _i : Fin (k+1),names.length*wordCap ((2*k)*(2*k)) k := Finset.sum_le_sum (fun i _ => each i)
       _ = _ := by simp

#print axioms path_bound
end WNPlane.SyllableSpans
