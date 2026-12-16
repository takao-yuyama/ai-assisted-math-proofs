import Std

/-! Finite arithmetic on sets of oriented Cayley edges and geometric cuts.
A finite covering list suffices; no decidability of the underlying group is assumed. -/
namespace MullerSchupp.CutCard
variable {X Y : Type}

def Finite (P : X → Prop) := ∃ xs : List X, ∀ x, P x → x ∈ xs

private theorem keep (P : X → Prop) (xs : List X) :
    ∃ ys : List X, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs ∧ P x := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,dup,spec⟩ := ih
    by_cases fresh : P a ∧ a ∉ ys
    · refine ⟨a::ys,List.nodup_cons.mpr ⟨fresh.2,dup⟩,?_⟩
      intro x; by_cases eq : x=a
      · subst x; simp [fresh.1]
      · simp [eq,spec]
    · refine ⟨ys,dup,?_⟩; intro x; by_cases eq : x=a
      · subst x; by_cases p : P a
        · have present : a ∈ ys := Classical.byContradiction (fun no => fresh ⟨p,no⟩); simp [present,p]
        · simp [spec,p]
      · simp [eq,spec]

theorem listing {P : X → Prop} (f : Finite P) : ∃ xs : List X, xs.Nodup ∧ ∀ x, x ∈ xs ↔ P x := by
  obtain ⟨ys,cover⟩ := f; obtain ⟨xs,dup,spec⟩ := keep P ys
  exact ⟨xs,dup,fun x => (spec x).trans ⟨And.right,fun hx => ⟨cover x hx,hx⟩⟩⟩

noncomputable def elements (P : X → Prop) : List X := by
  classical
  exact if h : Finite P then Classical.choose (listing h) else []

theorem elements_spec {P : X → Prop} (f : Finite P) : (elements P).Nodup ∧ ∀ x, x ∈ elements P ↔ P x := by
  classical
  simpa [elements,f] using Classical.choose_spec (listing f)

noncomputable def card (P : X → Prop) := (elements P).length

theorem card_eq {P : X → Prop} {xs : List X} (dup : xs.Nodup) (spec : ∀x,x∈xs ↔ P x) : card P=xs.length := by
  have s := elements_spec (show Finite P from ⟨xs,fun x hx => (spec x).mpr hx⟩)
  exact Nat.le_antisymm (s.1.length_le_of_subset (fun {x} hx => (spec x).mpr ((s.2 x).mp hx)))
    (dup.length_le_of_subset (fun {x} hx => (s.2 x).mpr ((spec x).mp hx)))

theorem within {P : X → Prop} {xs : List X} (cover : ∀x,P x → x∈xs) : card P≤xs.length :=
  (elements_spec (show Finite P from ⟨xs,cover⟩)).1.length_le_of_subset (fun {x} hx =>
    cover x (((elements_spec ⟨xs,cover⟩).2 x).mp hx))

theorem union {P Q : X → Prop} (p : Finite P) (q : Finite Q) : Finite (fun x => P x ∨ Q x) := by
  obtain ⟨xs,hx⟩ := p; obtain ⟨ys,hy⟩ := q
  exact ⟨xs++ys,fun x hx' => List.mem_append.mpr (hx'.imp (hx x) (hy x))⟩

theorem mono {P Q : X → Prop} (sub : ∀x,P x → Q x) (q : Finite Q) : Finite P := by
  obtain ⟨xs,hx⟩ := q; exact ⟨xs,fun x h => hx x (sub x h)⟩

def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem card_on {P : X → Prop} [DecidablePred P] {xs : List X} (dup : xs.Nodup) (cover : ∀ x, P x → x ∈ xs) :
    card P=(xs.map (fun x => ind (P x))).sum := by
  have spec : ∀x, x ∈ xs.filter (fun x => decide (P x)) ↔ P x := by
    intro x; simp only [List.mem_filter,decide_eq_true_eq]; exact ⟨And.right,fun hx => ⟨cover x hx,hx⟩⟩
  have nodup := (List.filter_sublist (p := fun x => decide (P x)) (l := xs)).nodup dup
  rw [card_eq nodup spec]
  clear cover spec nodup dup
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : P a <;> simp [h,ind,ih,Nat.add_comm]

private theorem sums {a b c d : X → Nat} (xs : List X) (h : ∀x,a x+b x≤c x+d x) :
    (xs.map a).sum+(xs.map b).sum ≤ (xs.map c).sum+(xs.map d).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => have e := h x; simp only [List.map_cons,List.sum_cons]; omega

theorem compare_four (A B C D : X → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (fa : Finite A) (fb : Finite B) (fc : Finite C) (fd : Finite D)
    (pointwise : ∀x,ind (A x)+ind (B x)≤ind (C x)+ind (D x)) :
    card A+card B≤card C+card D := by
  obtain ⟨xs,dup,all⟩ := listing (union (union fa fb) (union fc fd))
  rw [card_on dup (fun x hx => (all x).mpr (Or.inl (Or.inl hx))),
    card_on dup (fun x hx => (all x).mpr (Or.inl (Or.inr hx))),
    card_on dup (fun x hx => (all x).mpr (Or.inr (Or.inl hx))),
    card_on dup (fun x hx => (all x).mpr (Or.inr (Or.inr hx)))]
  exact sums xs pointwise

private theorem sums_lt {a b c d : X → Nat} (xs : List X) (h : ∀x,a x+b x≤c x+d x)
    {u : X} (mem : u ∈ xs) (strict : a u+b u<c u+d u) :
    (xs.map a).sum+(xs.map b).sum < (xs.map c).sum+(xs.map d).sum := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · have weak := sums xs h; omega
    · have top := h x; have weak := ih tail; omega

theorem compare_strict (A B C D : X → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (fa : Finite A) (fb : Finite B) (fc : Finite C) (fd : Finite D)
    (pointwise : ∀x,ind (A x)+ind (B x)≤ind (C x)+ind (D x)) {u : X}
    (member : C u ∨ D u) (strict : ind (A u)+ind (B u)<ind (C u)+ind (D u)) :
    card A+card B<card C+card D := by
  obtain ⟨xs,dup,all⟩ := listing (union (union fa fb) (union fc fd))
  rw [card_on dup (fun x hx => (all x).mpr (Or.inl (Or.inl hx))),
    card_on dup (fun x hx => (all x).mpr (Or.inl (Or.inr hx))),
    card_on dup (fun x hx => (all x).mpr (Or.inr (Or.inl hx))),
    card_on dup (fun x hx => (all x).mpr (Or.inr (Or.inr hx)))]
  exact sums_lt xs pointwise ((all u).mpr (Or.inr member)) strict

theorem bijection {P : X → Prop} {Q : Y → Prop} (f : X → Y) (g : Y → X)
    (left : ∀x,g (f x)=x) (right : ∀y,f (g y)=y) (preserve : ∀x,P x ↔ Q (f x)) (finite : Finite P) :
    card P=card Q := by
  obtain ⟨xs,dup,all⟩ := listing finite
  have inj : Function.Injective f := fun a b eq => by simpa only [left] using congrArg g eq
  have spec : ∀ y, y ∈ xs.map f ↔ Q y := by
    intro y; constructor
    · intro mem; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem; exact (preserve x).mp ((all x).mp hx)
    · intro hy; exact List.mem_map.mpr ⟨g y,(all _).mpr ((preserve _).mpr (by simpa only [right] using hy)),right _⟩
  have distinct : (xs.map f).Nodup := dup.map f (fun _ _ h eq => h (inj eq))
  rw [card_eq dup all,card_eq distinct spec,List.length_map]

end MullerSchupp.CutCard
