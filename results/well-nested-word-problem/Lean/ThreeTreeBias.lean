import ThreeTreeScanner

/-! Finite tuple representatives at bounded b-height. Replacing a selected node
preserves all heights on its outside context and hence its signed interior counts. -/

namespace WellNestedWordProblem.ThreeTree
namespace Grammar
open WellNestedWordProblem.WellNestedInsertion WellNestedWordProblem.ThreeTree.Scanner

def outside (q : Int→Letter→Int) (x : Int) : Context Letter→Tuple Letter→Int
  | [],_ => 0
  | .inl a :: c,xs => q x a + outside q (x+shift a) c xs
  | .inr j :: c,xs => outside q (height x (xs j)) c xs

theorem colored_const (q : Int→Letter→Int) (x : Int) (w : List Letter) (b : Bool) :
    counted q x (w.map (fun t => (t,b))) = if b then score q x w else 0 := by
  induction w generalizing x with
  | nil => cases b <;> rfl
  | cons a w ih => cases b <;> simp [counted, score, ih]

theorem color_height (w : List Letter) (b : Bool) : (w.map (fun t => (t,b))).map Prod.fst=w := by
  simp [List.map_map,Function.comp_def]

theorem color_partition (q : Int→Letter→Int) (x : Int) (c : Context Letter) (xs : Tuple Letter) :
    counted q x (painted c xs) + outside q x c xs = score q x (plug c xs) := by
  induction c generalizing x with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | inl t =>
      change (0 + counted q (x+shift t) (painted c xs)) + (q x t + outside q (x+shift t) c xs) =
        q x t + score q (x+shift t) (plug c xs)
      have := ih (x+shift t); omega
    | inr j =>
      change counted q x ((xs j).map (fun t => (t,true)) ++ painted c xs) + outside q (height x (xs j)) c xs =
        score q x (xs j ++ plug c xs)
      rw [counted_append, colored_const, color_height, score_append]
      have := ih (height x (xs j))
      simp only [ite_true]; omega

theorem same_outside (q : Int→Letter→Int) (x : Int) (c : Context Letter) (xs ys : Tuple Letter)
    (eqn : ∀ j∈holes c, height 0 (xs j)=height 0 (ys j)) : outside q x c xs = outside q x c ys := by
  induction c generalizing x with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | inl t => exact congrArg (_+·) (ih (x+shift t) eqn)
    | inr j =>
      have e := eqn j (by simp [holes])
      have rest := ih (height x (ys j)) (fun k hk => eqn k (by simpa [holes] using Or.inr hk))
      change outside q (height x (xs j)) c xs = outside q (height x (ys j)) c ys
      rw [height_from x (xs j), e, ← height_from x (ys j), rest]

theorem inner_bound (q : Int→Letter→Int) (one : UnitSteps q) (x : Int) (c : Context Letter) (xs : Tuple Letter) :
    let len := nsum (holes c) (fun j => (xs j).length);
    -(len : Int)≤counted q x (painted c xs) ∧ counted q x (painted c xs)≤(len : Int) := by
  induction c generalizing x with
  | nil => simp [holes,painted,counted]
  | cons a c ih =>
    cases a with
    | inl t =>
      change _ ≤ 0+counted q (x+shift t) (painted c xs) ∧ 0+counted q (x+shift t) (painted c xs)≤_
      simpa [holes] using ih (x+shift t)
    | inr j =>
      change -(↑((xs j).length+nsum (holes c) (fun i => (xs i).length)) : Int)≤counted q x ((xs j).map (fun t => (t,true)) ++ painted c xs) ∧ _
      have a := word_bound q one x (xs j)
      have b := ih (height x (xs j))
      simp only [painted, List.flatMap_cons] at *
      simp only [holes, List.filterMap_cons, nsum_cons, counted_append, colored_const, color_height, ite_true, Int.natCast_add] at *
      omega

theorem split_hole (c : Context T) (xs : Tuple T) (j : Nat) (hj : j∈holes c) :
    ∃ u v, plug c xs = u++xs j++v := by
  induction c with
  | nil => simp [holes] at hj
  | cons a c ih =>
    cases a with
    | inl t =>
      obtain ⟨u,v,eq⟩ := ih hj
      exact ⟨t::u,v,congrArg (t::·) eq⟩
    | inr i =>
      change j∈i::holes c at hj
      rcases List.mem_cons.mp hj with eq|eq
      · subst i; exact ⟨[],plug c xs,rfl⟩
      · obtain ⟨u,v,e⟩ := ih eq
        exact ⟨xs i++u,v,by change xs i++plug c xs=_; rw [e]; simp [List.append_assoc]⟩

def listsUpTo (alphabet : List α) : Nat→List (List α)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun x => (listsUpTo alphabet n).map (x::·))

theorem listsUpTo_full (a : List α) (n : Nat) (l : List α) (len : l.length≤n) (all : ∀ x∈l, x∈a) :
    l∈listsUpTo a n := by
  induction n generalizing l with
  | zero => have z : l=[] := List.length_eq_zero_iff.mp (by omega); simp [z,listsUpTo]
  | succ n ih =>
    cases l with
    | nil => simp [listsUpTo]
    | cons x l =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨x,all x (by simp),List.mem_map.mpr ⟨l,?_,rfl⟩⟩
      exact ih l (by simp at len; omega) (fun y hy => all y (by simp [hy]))

abbrev DataKey (N : Type) := Slot N Letter × List (Nat×Int)
def keyData (c : Context Letter) (xs : Tuple Letter) : List (Nat×Int) := (holes c).map (fun j => (j,height 0 (xs j)))

def alphabet (K M : Nat) : List (Nat×Int) :=
  (List.range K).flatMap (fun j => (List.range (2*M+1)).map (fun (r : Nat) => (j,(r : Int)-(M : Int))))

def keys (symbols : List N) (K M : Nat) : List (DataKey N) :=
  (symbols.map Slot.name ++ letters.map Slot.literal).flatMap (fun s => (listsUpTo (alphabet K M) K).map (fun u => (s,u)))

theorem key_mem {rs : List (Rule N Letter)} {start : N} {f : Letter→Nat} {w P} (d : Pick rs start f w P)
    (syms : List N) (all : ∀ n,n∈syms) (M : Nat) (slab : Slab M w) :
    (d.label,keyData d.ctx d.xs)∈keys syms (rankCap rs) M := by
  apply List.mem_flatMap.mpr
  refine ⟨d.label,?_,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  · cases eq : d.label with
    | name n => apply List.mem_append_left; exact List.mem_map.mpr ⟨n,all n,rfl⟩
    | literal t => apply List.mem_append_right; exact List.mem_map.mpr ⟨t,allLetters _,rfl⟩
  · apply listsUpTo_full
    · simpa [keyData] using hole_bound d.ctx d.distinct d.bounds
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      obtain ⟨u,v,eq⟩ := split_hole d.ctx d.xs j hj
      have lim := slab_piece slab (d.rebuild.symm.trans eq)
      let n := (height 0 (d.xs j)+(M : Int)).toNat
      have repr : (n : Int)=height 0 (d.xs j)+(M : Int) := by dsimp [n]; omega
      have upper : n<2*M+1 := by omega
      exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (d.bounds j hj),
        List.mem_map.mpr ⟨n,List.mem_range.mpr upper,by simp [repr]⟩⟩

def Realizes (rs : List (Rule N Letter)) (key : DataKey N) (xs : Tuple Letter) : Prop :=
  Raw rs key.1 xs ∧ ∀ p∈key.2, height 0 (xs p.1)=p.2

noncomputable def sample (rs : List (Rule N Letter)) (key : DataKey N) : Tuple Letter := by
  classical
  exact if has : ∃xs, Realizes rs key xs then Classical.choose has else fun _ => []

theorem sample_real {rs : List (Rule N Letter)} {key : DataKey N} (existsReal : ∃xs, Realizes rs key xs) :
    Realizes rs key (sample rs key) := by
  classical
  simp [sample,existsReal,Classical.choose_spec]

noncomputable def sampleLength (rs : List (Rule N Letter)) (key : DataKey N) : Nat :=
  nsum key.2 (fun p => (sample rs key p.1).length)

noncomputable def biasBound (rs : List (Rule N Letter)) (syms : List N) (M : Nat) : Nat :=
  nsum (keys syms (rankCap rs) M) (sampleLength rs)

theorem nsum_map (l : List α) (f : α→β) (g : β→Nat) : nsum (l.map f) g=nsum l (fun x => g (f x)) := by
  induction l with | nil => rfl | cons a l ih => simp [ih]

/-- Uniform over every marked parse of every test word in the chosen height slab.
It also applies simultaneously to every integer-coordinate probe. -/
theorem bounded_coordinate {rs : List (Rule N Letter)} {start : N} {f : Letter→Nat} {w P}
    (d : Pick rs start f w P) (syms : List N) (all : ∀ n,n∈syms) (M : Nat) (slab : Slab M w)
    (sound : ∀ x, RawLanguage rs start x → WordProblem x)
    (q : Int→Letter→Int) (one : UnitSteps q) (invariant : ∀ x, WordProblem x → score q 0 x=0) :
    -(biasBound rs syms M : Int)≤counted q 0 (painted d.ctx d.xs) ∧
      counted q 0 (painted d.ctx d.xs)≤(biasBound rs syms M : Int) := by
  let key : DataKey N := (d.label,keyData d.ctx d.xs)
  let ys := sample rs key
  have ex : Realizes rs key d.xs := by
    refine ⟨d.realized,?_⟩
    intro p hp; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp; rfl
  obtain ⟨der,matchData⟩ := sample_real (existsReal := ⟨d.xs,ex⟩)
  have matchHeight (i : Nat) (hi : i∈holes d.ctx) : height 0 (d.xs i)=height 0 (ys i) := by
    exact (matchData (i,height 0 (d.xs i)) (List.mem_map.mpr ⟨i,hi,rfl⟩)).symm
  have old := invariant _ (sound _ (d.admits d.xs d.realized))
  have new := invariant _ (sound _ (d.admits ys der))
  have p := color_partition q 0 d.ctx d.xs
  have r := color_partition q 0 d.ctx ys
  rw [same_outside q 0 d.ctx d.xs ys matchHeight] at p
  have len := nsum_member (keys syms (rankCap rs) M) (sampleLength rs) (key_mem d syms all M slab)
  change sampleLength rs key ≤ biasBound rs syms M at len
  change nsum ((holes d.ctx).map _) (fun a : Nat×Int => (ys a.1).length) ≤ _ at len
  rw [nsum_map] at len
  change nsum (holes d.ctx) (fun i => (ys i).length) ≤ _ at len
  have l := inner_bound q one 0 d.ctx ys
  dsimp only at l
  omega

end Grammar
end WellNestedWordProblem.ThreeTree
