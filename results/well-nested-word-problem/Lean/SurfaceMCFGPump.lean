import SurfaceMCFGBinary

/-! A bounded perturbation on a repeated label, including bounds for signed costs. -/

namespace WellNestedWordProblem.SurfaceMCFG.Binary
open TreeAdjoiningLanguages.HeadFiniteFibers

def chain : List A→List (Label A)
  | [] => [.seq []]
  | a::as => .seq (a::as):: .name a :: chain as

def namesFor (p : Production A) := Label.name p.head :: .weight p.point :: chain p.children
def alphabet (table : List (Production A)) (root : A) := Label.name root :: table.flatMap namesFor

private theorem chain_closed {a : A} {as : List A} (cs : List A) (h : Label.seq (a::as)∈chain cs) :
    Label.name a∈chain cs ∧ Label.seq as∈chain cs := by
  induction cs with
  | nil => simp [chain] at h
  | cons c cs ih =>
    simp only [chain,List.mem_cons,Label.seq.injEq,List.cons.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩ | ne | m
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (by cases as <;> simp [chain]))⟩
    · cases ne
    · obtain ⟨k,j⟩ := ih m
      exact ⟨Or.inr (Or.inr k),Or.inr (Or.inr j)⟩

private theorem children_named {table : List (Production A)} {root : A} {s l r : Label A}
    (rule : Fork table s l r) (h : s∈alphabet table root) : l∈alphabet table root ∧ r∈alphabet table root := by
  cases rule with
  | rule p hm =>
    constructor <;> apply List.mem_cons_of_mem <;> apply List.mem_flatMap.mpr
    · exact ⟨p,hm,by simp [namesFor]⟩
    · exact ⟨p,hm,by cases eq : p.children <;> simp [namesFor,eq,chain]⟩
  | cons a as =>
    obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp ((List.mem_cons.mp h).resolve_left (by simp))
    have inner : Label.seq (a::as)∈chain p.children := by simpa [namesFor] using hc
    obtain ⟨l,r⟩ := chain_closed _ inner
    exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,by simp [namesFor,l]⟩),
           List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,by simp [namesFor,r]⟩)⟩

def AllIn (vs : List N) : Tree N→Prop
  | .leaf a _ _ => a∈vs
  | .fork a l r => a∈vs ∧ AllIn vs l ∧ AllIn vs r

theorem allIn_of_valid {table : List (Production A)} {root : A} (t : Tree (Label A))
    (ok : Valid (rules table) t) (start : tag t∈alphabet table root) : AllIn (alphabet table root) t := by
  induction t with
  | leaf => exact start
  | fork a l r ih jh =>
    obtain ⟨x,y⟩ := children_named ok.1 start
    exact ⟨start,ih ok.2.1 x,jh ok.2.2 y⟩

private theorem inner_all {vs : List N} (C : List (Frame N)) (s : Tree N) (h : AllIn vs (fill C s)) : AllIn vs s := by
  induction C with
  | nil => exact h
  | cons a C ih => cases a with | left => exact ih h.2.1 | right => exact ih h.2.2

private theorem path_all {vs : List N} (C : List (Frame N)) (s : Tree N) (h : AllIn vs (fill C s)) :
    ∀ n∈names C s,n∈vs := by
  induction C with
  | nil =>
    intro n hn
    have e := List.mem_singleton.mp hn
    subst n
    cases s with | leaf => exact h | fork => exact h.1
  | cons a C ih =>
    intro n hn
    rcases List.mem_cons.mp hn with eq | tail
    · subst n; cases a <;> exact h.1
    · cases a with | left => exact ih h.2.1 n tail | right => exact ih h.2.2 n tail

def Point.norm (p : Point) := p.len+p.cost.natAbs

theorem Point.norm_add (p q : Point) : (p+q).norm≤p.norm+q.norm := by
  have e := Int.natAbs_add_le p.cost q.cost
  simp only [Point.norm,Point.len_add,Point.cost_add]; omega

def bound (table : List (Production A)) := 1+(table.map (fun p => p.point.norm)).sum

private theorem member_le_sum {l : List Nat} {n : Nat} (h : n∈l) : n≤l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.mp h with rfl | m <;> simp; exact Nat.le_trans (ih m) (by omega)

def totalMagnitude : Tree (Label A)→Nat
  | .leaf a _ _ => (emit a).norm
  | .fork _ l r => totalMagnitude l+totalMagnitude r

theorem value_bound (t : Tree (Label A)) : (value t).norm≤totalMagnitude t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | fork a t u ih jh => exact Nat.le_trans (Point.norm_add ..) (Nat.add_le_add ih jh)

theorem magnitude_bound {table : List (Production A)} (t : Tree (Label A)) (ok : Valid (rules table) t) :
    totalMagnitude t≤bound table*2^height t := by
  induction t with
  | leaf a i j =>
    have h := ok.1
    cases h with
    | seq => change 0≤_; omega
    | weight p mem =>
      have cap := member_le_sum (List.mem_map.mpr ⟨p,mem,rfl⟩ : p.point.norm∈table.map (fun r => r.point.norm))
      change p.point.norm≤bound table*2
      unfold bound; omega
  | fork a t u ih jh =>
    let b := bound table
    let h := max (height t) (height u)
    have l : totalMagnitude t≤b*2^h := Nat.le_trans (ih ok.2.1)
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)))
    have r : totalMagnitude u≤b*2^h := Nat.le_trans (jh ok.2.2)
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)))
    change totalMagnitude t+totalMagnitude u≤b*2^(h+1)
    rw [Nat.pow_succ,←Nat.mul_assoc]; omega

def growth : List (Frame (Label A))→Point
  | [] => 0
  | .left _ r::cs => value r+growth cs
  | .right _ l::cs => value l+growth cs

def magnitude : List (Frame (Label A))→Nat
  | [] => 0
  | .left _ r::cs => totalMagnitude r+magnitude cs
  | .right _ l::cs => totalMagnitude l+magnitude cs

theorem growth_bound (cs : List (Frame (Label A))) : (growth cs).norm≤magnitude cs := by
  induction cs with
  | nil => change 0≤0; decide
  | cons a cs ih => cases a <;> exact Nat.le_trans (Point.norm_add ..) (Nat.add_le_add (value_bound _) ih)

theorem value_fill (cs : List (Frame (Label A))) (s : Tree (Label A)) :
    value (fill cs s)=growth cs+value s := by
  induction cs with
  | nil => simp [fill,growth]
  | cons a cs ih =>
    cases a <;> simp only [fill,Frame.put,value,growth,ih] <;> ext <;> simp <;> omega

theorem magnitude_fill (cs : List (Frame (Label A))) (s : Tree (Label A)) :
    totalMagnitude (fill cs s)=magnitude cs+totalMagnitude s := by
  induction cs with
  | nil => simp [fill,magnitude]
  | cons a cs ih => cases a <;> simp only [fill,Frame.put,totalMagnitude,magnitude,ih] <;> omega

theorem value_iterate (cs : List (Frame (Label A))) (s : Tree (Label A)) (k : Nat) :
    value (iterate cs s k)=(growth cs).mul k + value s := by
  induction k with
  | zero => simp [iterate,Point.mul]; ext <;> simp
  | succ k ih =>
    rw [iterate,value_fill,ih]
    ext <;> simp [Point.mul,Nat.mul_succ,Int.mul_add] <;> omega

def cutoff (table : List (Production A)) (root : A) := bound table*2^((alphabet table root).length+1)

/-- Repetition near a deepest leaf. The signed cost is bounded by the sum of
absolute leaf costs in the small ancestor subtree. -/
theorem small_pump {table : List (Production A)} {root : A} {t : Tree (Label A)}
    (ok : Valid (rules table) t) (rt : tag t=.name root) (tall : (alphabet table root).length<height t) :
    ∃ pre loop s,t=fill pre (fill loop s) ∧ loop≠[] ∧ tag (fill loop s)=tag s ∧
      (growth loop).norm≤cutoff table root := by
  let vs := alphabet table root
  change vs.length<height t at tall
  have non : tag t∈vs := by simp [vs,rt,alphabet]
  have insideTags := allIn_of_valid t ok non
  obtain ⟨outer,small,e,depth⟩ := exact_height t (k := vs.length+1) (by omega) (by omega)
  obtain ⟨cs,leaf,es,length⟩ := deepest small
  have path := path_all cs leaf (es ▸ inner_all outer small (e ▸ insideTags))
  have repeats : ¬(names cs leaf).Nodup := fun nd => by
    have lim := nd.length_le_of_subset (fun {n} hn => path n hn)
    change (names cs leaf).length≤vs.length at lim
    omega
  obtain ⟨pre,loop,post,split,nonempty,same⟩ := repeat_on_path cs leaf repeats
  let s := fill post leaf
  have form : small=fill pre (fill loop s) := by simp [es,split,s]
  refine ⟨outer++pre,loop,s,by simp [e,form],nonempty,same,?_⟩
  have size := magnitude_bound small (inside outer (e ▸ ok))
  rw [depth,form,magnitude_fill,magnitude_fill] at size
  have h := growth_bound loop
  change _≤bound table*2^(vs.length+1)
  omega

end WellNestedWordProblem.SurfaceMCFG.Binary
