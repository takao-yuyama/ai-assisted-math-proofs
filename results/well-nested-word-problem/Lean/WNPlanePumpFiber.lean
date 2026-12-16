import WNPlanePumpPath
import Mathlib.Data.Finset.Card

/-! In any fixed visible fiber of a linear grammar, sufficiently many
marked letters yield a self-context that preserves the entire visible tuple.
Its erased pattern records only the placement of the hole components. -/
namespace WNPlane.Contexts
open WellNestedMCFG
variable {T B N A : Type}

def lists (letters : List A) : ℕ → List (List A)
  | 0 => [[]]
  | k+1 => [] :: letters.flatMap (fun a => (lists letters k).map (List.cons a))

theorem mem_lists (letters : List A) (w : List A) (k : ℕ) (length : w.length≤k)
    (mem : ∀a∈w,a∈letters) : w∈lists letters k := by
  induction k generalizing w with
  | zero => cases w with | nil => simp [lists] | cons a w => simp at length
  | succ k ih =>
    cases w with
    | nil => simp [lists]
    | cons a w =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,mem _ (by simp),List.mem_map.mpr ⟨w,ih w (by simpa using length)
          (fun x hx => mem _ (by simp [hx])),rfl⟩⟩)

theorem value_one (w : List T) : WellNestedWordProblem.MCFG.value (fun _ : T => (1:ℕ)) w=w.length := by
  induction w with | nil => rfl | cons a w ih => simp [ih,Nat.add_comm]

theorem part_length_le (w : List T) (xs : Tuple T) (i : w∈xs) : w.length≤xs.flatten.length := by
  induction xs with
  | nil => simp at i
  | cons a l ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp i with rfl|hl
    · omega
    · exact le_trans (ih hl) (by omega)

def color (f : T→List B) (s : State T N) : State B N := (s.1,mapWords f s.2)

private theorem visible_bound {G : Grammar T N} (f : T→List B) {s r : State T N} (h : Below G s r) :
    (color f s).2.flatten.length ≤ (color f r).2.flatten.length := by
  have eq (x : State T N) : (color f x).2.flatten.length = size (fun a => (f a).length) x.2 := by
    change (mapWords f _).flatten.length=_
    rw [←value_one,←size,size_map]
    simp only [value_one]
  rw [eq,eq]
  exact h.mono _

private theorem pigeon {X Y : Type} (f : X→Y) (xs : List X) (colors : List Y)
    (hc : ∀x∈xs, f x∈colors) (R : X→X→Prop) (pairs : xs.Pairwise R)
    (card : colors.length < xs.length) : ∃ a∈xs,∃b∈xs,R a b ∧ f a=f b := by
  classical
  by_contra! h
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine (List.pairwise_iff_getElem.mpr ?_)
    intro i j hi hj lt
    exact h xs[i] (List.getElem_mem ..) xs[j] (List.getElem_mem ..)
      (List.pairwise_iff_getElem.mp pairs i j hi hj lt)
  have sub : (xs.map f).toFinset ⊆ colors.toFinset := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (hc _ ha)
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,List.length_map] at le
  have bd := List.toFinset_card_le colors
  omega

noncomputable def base (G : Grammar T N) (m : T→ℕ) : ℕ :=
  1+(G.rules_finite.toFinset.toList.map (fun p => WellNestedWordProblem.MCFG.value m (terminals p.terms)+p.body.length)).sum

theorem base_cap (G : Grammar T N) (m : T→ℕ) (p : Rule T N) (hp : p∈G.rules) :
    WellNestedWordProblem.MCFG.value m (terminals p.terms)+p.body.length ≤ base G m := by
  classical
  have h : p∈G.rules_finite.toFinset.toList := by simpa
  have le_sum {x : ℕ} {l : List ℕ} (hx : x∈l) : x≤l.sum := by
    induction l with
    | nil => simp at hx
    | cons a l ih => rcases List.mem_cons.mp hx with rfl|hl <;> simp only [List.sum_cons]; omega; have := ih hl; omega
  have := le_sum (List.mem_map_of_mem (f := fun p : Rule T N =>
    WellNestedWordProblem.MCFG.value m (terminals p.terms)+p.body.length) h)
  unfold base
  omega

noncomputable def colors [Fintype B] [Fintype N] (G : Grammar T N) (L : ℕ) : List (State B N) :=
  (Finset.univ.toList : List N).flatMap fun a =>
    (lists (lists (Finset.univ.toList : List B) L) (G.arity a)).map (fun xs => (a,xs))

private theorem color_mem [Fintype B] [Fintype N] (G : Grammar T N) (f : T→List B)
    {s r : State T N} (h : Below G s r) (L : ℕ) (len : (color f r).2.flatten.length≤L) :
    color f s ∈ colors G L := by
  classical
  refine List.mem_flatMap.mpr ⟨s.1,by simp,List.mem_map.mpr ⟨(color f s).2,?_,rfl⟩⟩
  apply mem_lists
  · exact le_of_eq (by simpa [color,mapWords] using h.1.arity)
  · intro w hw
    exact mem_lists _ _ _ (le_trans (part_length_le _ _ hw) (le_trans (visible_bound f h) len)) (by simp)

theorem repetition [Fintype B] [Fintype N] (G : Grammar T N) (wn : G.WellNested) (f : T→List B)
    (m : T→ℕ) {s : State T N} (d : G.Derives s.1 s.2) (L : ℕ)
    (len : (color f s).2.flatten.length≤L)
    (large : (base G m)^((colors (B:=B) G L).length+1)<size m s.2) :
    ∃ (n:N) (xs:Tuple T) (F : Ctx G n n), Below G (n,xs) s ∧
      mapWords f (plug F.terms xs)=mapWords f xs ∧ size m xs < size m (plug F.terms xs) := by
  let cs := colors (B:=B) G L
  have path := large_chain G wn m (base G m) (by unfold base; omega) (base_cap G m) d (cs.length+1) large
  obtain ⟨xs,hx,hs,pairs⟩ := path
  obtain ⟨a,_,b,hb,⟨h,lt⟩,e⟩ := pigeon (color f) xs cs (fun x i => color_mem G f (hs x i) _ len)
    _ pairs (by omega)
  rcases a with ⟨n,as_⟩
  rcases b with ⟨j,bs⟩
  obtain rfl : n=j := congrArg Prod.fst e
  obtain ⟨_,F,hF⟩ := h
  exact ⟨n,bs,F,hs _ hb,by rw [hF]; exact congrArg Prod.snd e,by rwa [hF]⟩

end WNPlane.Contexts
