import HeadFiniteFibers
import PureCFGInput

namespace TreeAdjoiningWordProblem.PureCFGBounds
open TreeAdjoiningLanguages.HeadFiniteFibers

private def leaves (n K : Nat) : List (Tree (Fin n)) :=
  (List.finRange n).flatMap fun m => (List.range (K+1)).map fun a => .leaf m a 0

private def trees (n K : Nat) : Nat → List (Tree (Fin n))
  | 0 => []
  | k+1 => leaves n K ++ (List.finRange n).flatMap fun m =>
      (trees n K k).flatMap fun l => (trees n K k).map fun r => .fork m l r

private theorem covered (h : Rules (Fin n)) (K : Nat)
    (leafBound : ∀ m a b, h.leaf m a b → a≤K ∧ b=0) (t : Tree (Fin n))
    (v : Valid h t) (k : Nat) (short : height t≤k) : t∈trees n K k := by
  induction k generalizing t with
  | zero => cases t <;> simp [height] at short
  | succ k ih =>
    cases t with
    | leaf m a b =>
      obtain ⟨le,rfl⟩ := leafBound m a b v
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      exact ⟨m, List.mem_finRange _, List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩⟩
    | fork m l r =>
      simp only [height] at short
      have hl := ih l v.2.1 (by omega)
      have hr := ih r v.2.2 (by omega)
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨m,List.mem_finRange _,List.mem_flatMap.mpr
        ⟨l,hl,List.mem_map.mpr ⟨r,hr,rfl⟩⟩⟩

private def paths {N : Type} : Tree N → List (List (Frame N))
  | .leaf .. => [[]]
  | .fork n l r => [] :: (paths l).map (Frame.left n r :: ·) ++
      (paths r).map (Frame.right n l :: ·)

private theorem in_paths {N : Type} (C : List (Frame N)) (s : Tree N) :
    C ∈ paths (fill C s) := by
  induction C with
  | nil => cases s <;> simp [fill,paths]
  | cons a cs ih =>
    cases a <;> simp [fill,Frame.put,paths,List.mem_map,ih]

private def prefixes {X : Type} : List X → List (List X)
  | [] => [[]]
  | x::xs => [] :: (prefixes xs).map (x :: ·)

private def factors {X : Type} : List X → List (List X)
  | [] => [[]]
  | x::xs => prefixes (x::xs) ++ factors xs

private theorem prefix_mem {X : Type} (u v : List X) : u∈prefixes (u++v) := by
  induction u with
  | nil => cases v <;> simp [prefixes]
  | cons x xs ih => simp [prefixes,List.mem_map,ih]

private theorem factor_mem {X : Type} (a b c : List X) : b∈factors (a++b++c) := by
  induction a with
  | nil =>
    cases b with
    | nil => cases c <;> simp [factors,prefixes]
    | cons x xs =>
      apply List.mem_append_left
      exact prefix_mem (x::xs) c
  | cons x xs ih =>
    exact List.mem_append_right _ ih

private def asPair {X : Type} : List X → Option (X × List X)
  | [] => none
  | a :: l => some (a,l)

private def rootLabel {N : Type} (foot : N) : List (Frame N) → N
  | [] => foot
  | f::_ => f.label

private theorem fill_label {N : Type} (C : List (Frame N)) (s : Tree N) :
    tag (fill C s) = rootLabel (tag s) C := by
  cases C with
  | nil => rfl
  | cons a rest => exact tag_put a _

private def localRules {N : Type} (h : Rules N) (foot : N) : List (Frame N) → Prop
  | [] => True
  | .left m r :: rest =>
    h.fork m (rootLabel foot rest) (tag r) ∧ localRules h foot rest ∧ Valid h r
  | .right m l :: rest =>
    h.fork m (tag l) (rootLabel foot rest) ∧ Valid h l ∧ localRules h foot rest

private theorem local_exact {N : Type} (h : Rules N) (s : Tree N) (valid : Valid h s)
    (C : List (Frame N)) : localRules h (tag s) C ↔ Valid h (fill C s) := by
  induction C with
  | nil => simpa [localRules,fill] using valid
  | cons f rest ih =>
    cases f <;> simp only [localRules,fill,Frame.put,Valid,fill_label,ih]

theorem book {T : Type} (h : TreeAdjoiningLanguages.HeadFiniteFibers.Rules (Fin n)) (α : List T)
    (leafBound : ∀ m a b, h.leaf m a b → a ≤ α.length ∧ b=0) :
    ∃ init : List (Tree (Fin n)), ∃ aux : List (Frame (Fin n) × List (Frame (Fin n))),
      (∀ t∈init, Valid h t) ∧
      (∀ q∈aux, ∀ t, tag t=q.1.label → Valid h t → Valid h (fill (q.1::q.2) t)) ∧
      ∀ t, Valid h t → t∈init ∨ ∃ pre q s, q∈aux ∧ t=fill pre (fill (q.1::q.2) s) ∧
        q.1.label=tag s ∧ Valid h (fill pre s) ∧ nodes (fill pre s)<nodes t := by
  classical
  let pool := trees n α.length (n+1)
  let stable (q : Frame (Fin n) × List (Frame (Fin n))) :=
    localRules h q.1.label (q.1::q.2)
  let found := ((pool.flatMap paths).flatMap factors).filterMap asPair
  let init := pool.filter (fun t => decide (Valid h t))
  let aux := found.filter (fun q => decide (stable q))
  refine ⟨init,aux,?_,?_,?_⟩
  · intro t mem
    simpa using (List.mem_filter.mp mem).2
  · intro q mem t sameTag valid
    apply (local_exact h t valid _).mp
    rw [sameTag]
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  · intro t valid
    by_cases short : height t ≤ n+1
    · exact Or.inl (List.mem_filter.mpr ⟨covered h _ leafBound t valid _ short, by simpa⟩)
    · right
      obtain ⟨outside,small,whole,depth⟩ := exact_height t (k:=n+1) (by omega) (by omega)
      obtain ⟨C,leaf,smallEq,len⟩ := deepest small
      have dup : ¬(names C leaf).Nodup := by
        intro nd
        have bound := nd.length_le_of_subset (l₂ := List.finRange n)
          (fun {a} _ => List.mem_finRange a)
        simp at bound
        omega
      obtain ⟨before,loop,after,split,nonempty,same⟩ := repeat_on_path C leaf dup
      cases loop with
      | nil => contradiction
      | cons a rest =>
        let s := fill after leaf
        have inner : small=fill before (fill (a::rest) s) := by
          rw [smallEq,split,fill_append,fill_append]
        have flat : t=fill (outside++before) (fill (a::rest) s) := by simp [whole,inner]
        have vs := inside outside (whole ▸ valid)
        have vi := inside before (inner ▸ vs)
        have base := inside (a::rest) vi
        have label : a.label=tag s := by simpa [s,fill] using same
        have stableQ : stable (a,rest) := by
          change localRules h a.label (a::rest)
          rw [label]
          exact (local_exact h s base _).mpr vi
        have p : small∈pool := covered h _ leafBound small vs _ (by omega)
        have memC : C∈paths small := smallEq ▸ in_paths C leaf
        have factor : a::rest∈factors C := split ▸ factor_mem before (a::rest) after
        have foundQ : (a,rest)∈found := List.mem_filterMap.mpr
          ⟨a::rest,List.mem_flatMap.mpr ⟨C,List.mem_flatMap.mpr ⟨small,p,memC⟩,factor⟩,rfl⟩
        refine ⟨outside++before,(a,rest),s,
          List.mem_filter.mpr ⟨foundQ,by simpa⟩,flat,label,?_,?_⟩
        · exact replace _ (by simpa [fill] using label) (flat ▸ valid) base
        · have more := nodes_positive (show a::rest≠[] by simp)
          rw [flat]
          simp only [nodes,measure_fill]
          omega

end TreeAdjoiningWordProblem.PureCFGBounds

