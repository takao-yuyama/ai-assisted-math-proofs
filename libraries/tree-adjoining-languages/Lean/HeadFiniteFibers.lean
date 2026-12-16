import HeadSimulation

/-! A finite-fiber growth bound for the two additive weights of binary
head-grammar trees. A repeated label near the bottom gives a uniformly small
pump. A pump with zero first weight has zero second weight by finite fibers. -/
namespace TreeAdjoiningLanguages.HeadFiniteFibers

variable {N : Type}
inductive Tree (N : Type) where
  | leaf (name : N) (a b : Nat)
  | fork (name : N) (left right : Tree N)

def tag : Tree N → N | .leaf n _ _ | .fork n _ _ => n

def mass (c : Nat) (f : Nat → Nat → Nat) : Tree N → Nat
  | .leaf _ a b => f a b
  | .fork _ l r => c+mass c f l+mass c f r

abbrev fst := @mass N 0 (fun a _ => a)
abbrev snd := @mass N 0 (fun _ b => b)
abbrev nodes := @mass N 1 (fun _ _ => 1)

def height : Tree N → Nat
  | .leaf .. => 1
  | .fork _ l r => max (height l) (height r)+1

structure Rules (N : Type) where
  leaf : N → Nat → Nat → Prop
  fork : N → N → N → Prop
  small : ∀ n a b, leaf n a b → b ≤ 2

def Valid (h : Rules N) : Tree N → Prop
  | .leaf n a b => h.leaf n a b
  | .fork n l r => h.fork n (tag l) (tag r) ∧ Valid h l ∧ Valid h r

inductive Frame (N : Type) where
  | left (n : N) (right : Tree N)
  | right (n : N) (left : Tree N)

def Frame.put : Frame N → Tree N → Tree N
  | .left n r, t => .fork n t r
  | .right n l, t => .fork n l t

def Frame.label : Frame N → N | .left n _ | .right n _ => n

def fill : List (Frame N) → Tree N → Tree N
  | [], t => t
  | a::as, t => a.put (fill as t)

@[simp] theorem tag_put (a : Frame N) (t : Tree N) : tag (a.put t)=a.label := by cases a <;> rfl
@[simp] theorem fill_append (C D : List (Frame N)) (t : Tree N) : fill (C++D) t=fill C (fill D t) := by
  induction C with | nil => rfl | cons a xs ih => simp [fill,ih]

def offset (c : Nat) (f : Nat → Nat → Nat) : List (Frame N) → Nat
  | [] => 0
  | .left _ r::as => c+mass c f r+offset c f as
  | .right _ l::as => c+mass c f l+offset c f as

theorem measure_fill (c : Nat) (f : Nat → Nat → Nat) (C : List (Frame N)) (t : Tree N) :
    mass c f (fill C t)=offset c f C+mass c f t := by
  induction C with
  | nil => simp [fill,offset]
  | cons a C ih => cases a <;> simp only [fill,Frame.put,mass,offset,ih] <;> omega

theorem nodes_positive {C : List (Frame N)} (nonempty : C ≠ []) :
    0<offset 1 (fun _ _ => 1) C := by
  cases C with
  | nil => contradiction
  | cons a C => cases a <;> simp [offset] <;> omega

theorem replace_tag {t s : Tree N} (same : tag t=tag s) (C : List (Frame N)) :
    tag (fill C t)=tag (fill C s) := by cases C <;> simp [fill,same]

theorem inside {h : Rules N} (C : List (Frame N)) {t : Tree N} (valid : Valid h (fill C t)) : Valid h t := by
  induction C with
  | nil => exact valid
  | cons a C ih =>
    cases a with
    | left _ _ => exact ih valid.2.1
    | right _ _ => exact ih valid.2.2

theorem replace {h : Rules N} (C : List (Frame N)) {t s : Tree N}
    (same : tag t=tag s) (valid : Valid h (fill C t)) (vs : Valid h s) : Valid h (fill C s) := by
  induction C with
  | nil => exact vs
  | cons a C ih =>
    have tagEq := replace_tag same C
    cases a with
    | left _ _ => exact ⟨by rw [← tagEq]; exact valid.1,ih valid.2.1,valid.2.2⟩
    | right _ _ => exact ⟨by rw [← tagEq]; exact valid.1,valid.2.1,ih valid.2.2⟩

theorem bounded_tree (h : Rules N) {t : Tree N} (ok : Valid h t) : snd t ≤ 2^height t := by
  induction t with
  | leaf n a b => exact h.small _ _ _ ok
  | fork n l r il ir =>
    have left := Nat.le_trans (il ok.2.1) (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left (height l) (height r)))
    have right := Nat.le_trans (ir ok.2.2) (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right (height l) (height r)))
    change 0+snd l+snd r ≤ 2 ^ (max (height l) (height r)+1)
    rw [Nat.pow_succ]; omega

theorem exact_height (t : Tree N) {k : Nat} (pos : 0<k) (tall : k≤height t) :
    ∃ C s, t=fill C s ∧ height s=k := by
  induction t with
  | leaf n a b => exact ⟨[],_,rfl,by change 1=k; change k≤1 at tall; omega⟩
  | fork n l r il ir =>
    by_cases eq : height (.fork n l r)=k
    · exact ⟨[],_,rfl,eq⟩
    · simp only [height] at eq tall
      by_cases long : k≤height l
      · obtain ⟨C,s,e,v⟩ := il long
        exact ⟨.left n r::C,s,by simp [fill,Frame.put,e],v⟩
      · obtain ⟨C,s,e,v⟩ := ir (by omega)
        exact ⟨.right n l::C,s,by simp [fill,Frame.put,e],v⟩

def names (C : List (Frame N)) (s : Tree N) := C.map Frame.label ++ [tag s]

theorem deepest (t : Tree N) : ∃ C s, t=fill C s ∧ (names C s).length=height t := by
  induction t with
  | leaf n a b => exact ⟨[],_,rfl,rfl⟩
  | fork n l r il ir =>
    by_cases le : height r≤height l
    · obtain ⟨C,s,e,len⟩ := il
      refine ⟨.left n r::C,s,by simp [fill,Frame.put,e],?_⟩
      simp only [names,List.length_append,List.length_map,List.length_cons,List.length_nil,height] at *
      omega
    · obtain ⟨C,s,e,len⟩ := ir
      refine ⟨.right n l::C,s,by simp [fill,Frame.put,e],?_⟩
      simp only [names,List.length_append,List.length_map,List.length_cons,List.length_nil,height] at *
      omega

theorem locate (C : List (Frame N)) (s : Tree N) {n : N} (h : n ∈ names C s) :
    ∃ pre post, C=pre++post ∧ tag (fill post s)=n := by
  induction C with
  | nil => exact ⟨[],[],rfl,by simpa [names,fill] using (List.mem_singleton.mp h).symm⟩
  | cons a C ih =>
    rcases List.mem_cons.mp h with eq | tail
    · exact ⟨[],a::C,rfl,by simp [fill,eq]⟩
    · obtain ⟨pre,post,e,he⟩ := ih tail; exact ⟨a::pre,post,by simp [e],he⟩

theorem repeat_on_path (C : List (Frame N)) (s : Tree N) (repeated : ¬(names C s).Nodup) :
    ∃ pre loop post, C=pre++loop++post ∧ loop≠[] ∧ tag (fill loop (fill post s))=tag (fill post s) := by
  classical
  induction C with
  | nil => simp [names] at repeated
  | cons a C ih =>
    change ¬ (a.label :: names C s).Nodup at repeated
    by_cases present : a.label ∈ names C s
    · obtain ⟨left,right,e,same⟩ := locate C s present
      exact ⟨[],a::left,right,by simp [e],by simp,by simp [fill,same]⟩
    · obtain ⟨pre,loop,post,e,nonempty,same⟩ := ih (fun good => repeated (List.nodup_cons.mpr ⟨present,good⟩))
      exact ⟨a::pre,loop,post,by simp [e],nonempty,same⟩

/-- A small pump and its ambient context, independent of word order. -/
theorem find_pump (h : Rules N) (vs : List N) (covers : ∀ a, a ∈ vs) {t : Tree N}
    (ok : Valid h t) (tall : vs.length<height t) :
    ∃ pre loop s, t=fill pre (fill loop s) ∧ loop≠[] ∧ tag (fill loop s)=tag s ∧
      offset 0 (fun _ b => b) loop ≤ 2^(vs.length+1) := by
  obtain ⟨outer,small,e,depth⟩ := exact_height t (k := vs.length+1) (by omega) (by omega)
  obtain ⟨C,leaf,es,len⟩ := deepest small
  have duplicate : ¬(names C leaf).Nodup := fun nodup => by
    have bound := nodup.length_le_of_subset (fun {a} _ => covers a)
    omega
  obtain ⟨pre,loop,post,split,nonempty,same⟩ := repeat_on_path C leaf duplicate
  let s := fill post leaf
  have form : small=fill pre (fill loop s) := by simp [es,split,s]
  have root : t=fill (outer++pre) (fill loop s) := by simp [e,form]
  refine ⟨outer++pre,loop,s,root,nonempty,same,?_⟩
  have bound := bounded_tree h (inside outer (e ▸ ok))
  rw [depth] at bound
  unfold snd at bound
  rw [form,measure_fill,measure_fill] at bound
  omega

def iterate (C : List (Frame N)) (s : Tree N) : Nat → Tree N
  | 0 => s
  | k+1 => fill C (iterate C s k)

theorem iter_tag (C : List (Frame N)) {s : Tree N} (same : tag (fill C s)=tag s) (k : Nat) :
    tag (iterate C s k)=tag s := by
  induction k with
  | zero => rfl
  | succ k ih => exact (replace_tag ih C).trans same

theorem iter_valid (C : List (Frame N)) {s : Tree N} {h : Rules N}
    (same : tag (fill C s)=tag s) (valid : Valid h (fill C s)) (k : Nat) : Valid h (iterate C s k) := by
  induction k with
  | zero => exact inside C valid
  | succ k ih => exact replace C (iter_tag C same k).symm valid ih

theorem iter_mass (c : Nat) (f : Nat → Nat → Nat) (C : List (Frame N)) (s : Tree N) (k : Nat) :
    mass c f (iterate C s k)=offset c f C*k+mass c f s := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => simp only [iterate,measure_fill,ih,Nat.mul_succ]; omega

def FiniteFibers (h : Rules N) (accept : N → Prop) :=
  ∀ m, ∃ bound, ∀ t, Valid h t → accept (tag t) → fst t=m → snd t≤bound

theorem zero_pump {h : Rules N} {accept : N → Prop} (finite : FiniteFibers h accept)
    (pre loop : List (Frame N)) (s : Tree N) (ok : Valid h (fill pre (fill loop s)))
    (accepted : accept (tag (fill pre (fill loop s)))) (same : tag (fill loop s)=tag s)
    (zero : offset 0 (fun a _ => a) loop=0) : offset 0 (fun _ b => b) loop=0 := by
  let m := fst (fill pre s)
  obtain ⟨bound,limited⟩ := finite m
  let k := bound+1
  have tags := (iter_tag loop same k).trans same.symm
  have va := replace pre tags.symm ok (iter_valid loop same (inside pre ok) k)
  have ac : accept (tag (fill pre (iterate loop s k))) := (replace_tag tags pre) ▸ accepted
  have count : fst (fill pre (iterate loop s k))=m := by simp [m,fst,measure_fill,iter_mass,zero]
  have cap := limited _ va ac count
  simp only [snd,measure_fill,iter_mass] at cap
  by_cases eq : offset 0 (fun _ b => b) loop=0
  · exact eq
  · have plenty := Nat.mul_le_mul_right k (show 1≤offset 0 (fun _ b => b) loop by omega)
    rw [Nat.one_mul] at plenty
    dsimp [k] at *
    omega

/-- A direct linear bound; the admissible root names may be a finite-state
condition coming from intersection with a regular language. -/
theorem finite_fiber_linear (h : Rules N) (accept : N → Prop) (vs : List N)
    (covers : ∀ a, a ∈ vs) (finite : FiniteFibers h accept) (t : Tree N)
    (ok : Valid h t) (accepted : accept (tag t)) : snd t ≤ 2^(vs.length+1)*(fst t+1) := by
  let K := 2^(vs.length+1)
  suffices claim : ∀ n, ∀ s : Tree N, nodes s=n → Valid h s → accept (tag s) → snd s≤K*(fst s+1) by
    exact claim _ t rfl ok accepted
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t size ok accepted
    by_cases short : height t≤vs.length
    · have bound := Nat.le_trans (bounded_tree h ok) (Nat.pow_le_pow_right (by decide : 0<2) (show height t≤vs.length+1 by omega))
      have enough := Nat.mul_le_mul_left K (show 1≤fst t+1 by omega)
      rw [Nat.mul_one] at enough
      exact Nat.le_trans bound enough
    · obtain ⟨pre,loop,s,form,nonempty,same,small⟩ := find_pump h vs covers ok (by omega)
      subst t
      let cut := fill pre s
      have valid := replace pre same ok (inside loop (inside pre ok))
      have acceptCut : accept (tag cut) := (replace_tag same pre) ▸ accepted
      have decrease : nodes cut<n := by
        have lt := nodes_positive nonempty
        simp only [nodes,measure_fill] at size
        simp only [cut,nodes,measure_fill]; omega
      have reduced := ih _ decrease cut rfl valid acceptCut
      let a := offset 0 (fun a _ => a) loop
      let b := offset 0 (fun _ b => b) loop
      have pump : b≤K*a := by
        by_cases zero : a=0
        · rw [show b=0 from zero_pump finite pre loop s ok accepted same zero]; omega
        · have gain := Nat.mul_le_mul_left K (show 1≤a by omega)
          rw [Nat.mul_one] at gain; exact Nat.le_trans small gain
      have origX : fst (fill pre (fill loop s))=a+fst cut := by simp [a,cut,fst,measure_fill]; omega
      have origY : snd (fill pre (fill loop s))=b+snd cut := by simp [b,cut,snd,measure_fill]; omega
      rw [origX,origY,Nat.add_assoc,Nat.mul_add]
      exact Nat.add_le_add pump reduced

open MullerSchupp.HeadSimulation
variable {T : Type}

/-- Forget component order in a head derivation while retaining both counts. -/
def ofHead (h : HeadRules N T) (f g : T → Bool) : Rules N where
  leaf A i j := ∃ a b, h.terminal A a b ∧ (a.toList++b.toList).countP f=i ∧ (a.toList++b.toList).countP g=j
  fork A B C := h.left A B C ∨ h.right A B C ∨ h.wrap A B C
  small := by
    rintro _ _ _ ⟨a,b,_,_,rfl⟩
    have e := List.countP_le_length (l := a.toList++b.toList) (p := g)
    exact Nat.le_trans e (by cases a <;> cases b <;> simp)

theorem tree_of_head {h : HeadRules N T} (f g : T → Bool) {A u v} (d : Head h A u v) :
    ∃ t, Valid (ofHead h f g) t ∧ tag t=A ∧ fst t=(u++v).countP f ∧ snd t=(u++v).countP g := by
  induction d with
  | @terminal A a b rule =>
    exact ⟨.leaf A _ _,⟨a,b,rule,rfl,rfl⟩,rfl,rfl,rfl⟩
  | @left A B C u v x y rule _ _ ih jh =>
    obtain ⟨l,hl,tl,fl,sl⟩ := ih; obtain ⟨r,hr,tr,fr,sr⟩ := jh
    refine ⟨.fork A l r,⟨tl ▸ tr ▸ Or.inl rule,hl,hr⟩,rfl,?_,?_⟩ <;>
      simp only [fst,snd,mass,Nat.zero_add] at * <;> simp only [List.countP_append] at * <;> omega
  | @right A B C u v x y rule _ _ ih jh =>
    obtain ⟨l,hl,tl,fl,sl⟩ := ih; obtain ⟨r,hr,tr,fr,sr⟩ := jh
    refine ⟨.fork A l r,⟨tl ▸ tr ▸ Or.inr (Or.inl rule),hl,hr⟩,rfl,?_,?_⟩ <;>
      simp only [fst,snd,mass,Nat.zero_add] at * <;> simp only [List.countP_append] at * <;> omega
  | @wrap A B C u v x y rule _ _ ih jh =>
    obtain ⟨l,hl,tl,fl,sl⟩ := ih; obtain ⟨r,hr,tr,fr,sr⟩ := jh
    refine ⟨.fork A l r,⟨tl ▸ tr ▸ Or.inr (Or.inr rule),hl,hr⟩,rfl,?_,?_⟩ <;>
      simp only [fst,snd,mass,Nat.zero_add] at * <;> simp only [List.countP_append] at * <;> omega

theorem head_of_tree (h : HeadRules N T) (f g : T → Bool) (t : Tree N) (ok : Valid (ofHead h f g) t) :
    ∃ u v, Head h (tag t) u v ∧ (u++v).countP f=fst t ∧ (u++v).countP g=snd t := by
  induction t with
  | leaf n i j =>
    obtain ⟨a,b,rule,one,two⟩ := ok; exact ⟨_,_,.terminal rule,one,two⟩
  | fork n l r il ir =>
    obtain ⟨u,v,du,fu,gu⟩ := il ok.2.1
    obtain ⟨x,y,dx,fx,gx⟩ := ir ok.2.2
    rcases ok.1 with left | right | wrap
    · refine ⟨_,_,.left left du dx,?_,?_⟩ <;>
        simp only [fst,snd,mass,List.countP_append,Nat.zero_add] at * <;> omega
    · refine ⟨_,_,.right right du dx,?_,?_⟩ <;>
        simp only [fst,snd,mass,List.countP_append,Nat.zero_add] at * <;> omega
    · refine ⟨_,_,.wrap wrap du dx,?_,?_⟩ <;>
        simp only [fst,snd,mass,List.countP_append,Nat.zero_add] at * <;> omega

theorem head_linear (h : HeadRules N T) (accept : N → Prop) (names : List N) (covers : ∀ x, x ∈ names)
    (f g : T → Bool) (finite : ∀ m, ∃ bound, ∀ {A u v}, accept A → Head h A u v →
      (u++v).countP f=m → (u++v).countP g≤bound)
    {A u v} (root : accept A) (d : Head h A u v) :
    (u++v).countP g ≤ 2^(names.length+1)*((u++v).countP f+1) := by
  have fibers : FiniteFibers (ofHead h f g) accept := by
    intro m; obtain ⟨M,bound⟩ := finite m; refine ⟨M,?_⟩
    intro t ok acc hm
    obtain ⟨x,y,tree,one,two⟩ := head_of_tree h f g t ok
    rw [← two]; exact bound acc tree (one.trans hm)
  obtain ⟨t,ok,tagged,one,two⟩ := tree_of_head f g d
  rw [← one,← two]; exact finite_fiber_linear _ _ _ covers fibers t ok (tagged ▸ root)

end TreeAdjoiningLanguages.HeadFiniteFibers
