import Mcflwn.Context

/-! At two independently varying child positions, noncrossing gives a nested
configuration. A copy equation forces the factors in both children to be thin. -/
namespace Mcflwn

open WellNestedMCFG Letter

theorem eq_of_append_sep_eq_double {l r w : Word} (hl : sep ∉ l) (hw : sep ∉ w)
    (he : l ++ [sep] ++ r = double w) : l = w ∧ r = w := by
  simp only [double, List.append_assoc, List.singleton_append] at he
  rcases List.append_eq_append_iff.mp he with ⟨s, h, e⟩ | ⟨s, h, e⟩
  · cases s with
    | nil => simp at h e; exact ⟨h.symm, e⟩
    | cons x xs =>
      have hx := (List.cons.inj e).1
      subst x
      simp [h] at hw
  · cases s with
    | nil => simp at h e; exact ⟨h, e.symm⟩
    | cons x xs =>
      have hx := (List.cons.inj e).1
      subst x
      simp [h] at hl

theorem count_sep_eq_one_of_mem_copyLanguage {w : Word} (h : w ∈ copyLanguage) : w.count sep = 1 := by
  obtain ⟨v,hv,rfl⟩ := h
  simp [double, List.count_eq_zero.mpr (sep_notMem_of_mem_baseLanguage hv)]

private theorem sep_mem_middle {Y Z : Type} [Nonempty Y] [Nonempty Z]
    (u v : Y → Word) (m : Z → Word)
    (he : ∀ y z, u y ++ m z ++ v y ∈ copyLanguage)
    (hm : ∀ k, ∃ z, k < (m z).length) (z : Z) : sep ∈ m z := by
  by_contra hn
  let y := Classical.arbitrary Y
  have h := count_sep_eq_one_of_mem_copyLanguage (he y z)
  rw [List.count_append, List.count_append, List.count_eq_zero.mpr hn] at h
  obtain ⟨z', hz'⟩ := hm ((u y).length + (v y).length)
  obtain ⟨w,hw,eq⟩ := he y z'
  have hl := congrArg List.length eq
  simp only [double, List.length_append, List.length_singleton] at hl
  have hs := sep_notMem_of_mem_baseLanguage hw
  by_cases hu : sep ∈ u y
  · have hf : (u y).length ≥ w.length + 1 := by
      have hp : u y <+: double w := by
        rw [eq]
        exact ⟨m z' ++ v y, by simp⟩
      rcases List.prefix_or_prefix_of_prefix hp
        (List.prefix_append (w ++ [sep]) w) with h₁ | h₁
      · have h₂ : w <+: u y :=
          (List.prefix_or_prefix_of_prefix hp (show w <+: double w from
            ⟨[sep] ++ w, by simp [double]⟩)).resolve_left (fun h₃ => hs (h₃.mem hu))
        have h₃ := h₂.length_le
        have h₄ : w ≠ u y := fun e => hs (e ▸ hu)
        exact Nat.lt_of_le_of_ne h₃ (fun e => h₄ (h₂.eq_of_length e))
      · simpa using h₁.length_le
    omega
  · have hv : sep ∈ v y := by
      by_contra hn'
      rw [List.count_eq_zero.mpr hu, List.count_eq_zero.mpr hn'] at h
      omega
    have hp : v y <:+ double w := by rw [eq]; exact List.suffix_append _ _
    have h₁ := (List.suffix_or_suffix_of_suffix hp (List.suffix_append (w ++ [sep]) w)).resolve_left
      (fun h₂ => hs (h₂.mem hv))
    have h₂ := h₁.length_le
    have h₃ : w ≠ v y := fun e => hs (e ▸ hv)
    have := Nat.lt_of_le_of_ne h₂ (fun e => h₃ (h₁.eq_of_length e))
    omega

theorem exists_thin_of_nested {Y Z : Type} [Nonempty Y] [Nonempty Z]
    (u v : Y → Word) (m : Z → Word)
    (he : ∀ y z, u y ++ m z ++ v y ∈ copyLanguage)
    (hy : ∀ k, ∃ y, k < (u y).length + (v y).length)
    (hm : ∀ k, ∃ z, k < (m z).length) :
    ∃ C, (∀ y, Thin C (u y) ∧ Thin C (v y)) ∧ ∀ z, Thin C (m z) := by
  have inside := sep_mem_middle u v m he hm
  have hs (y : Y) (z : Z) : sep ∉ u y ∧ sep ∉ v y ∧ (m z).count sep = 1 := by
    have h := count_sep_eq_one_of_mem_copyLanguage (he y z)
    rw [List.count_append, List.count_append] at h
    have := List.count_pos_iff.mpr (inside z)
    rw [← List.count_eq_zero, ← List.count_eq_zero]
    omega
  have split (z : Z) : ∃ l r, m z = l ++ [sep] ++ r ∧ sep ∉ l := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem (inside z)
    refine ⟨l,r,by simp [eq], ?_⟩
    have h := (hs (Classical.arbitrary Y) z).2.2
    rw [eq, List.count_append, List.count_cons_self] at h
    exact List.count_eq_zero.mp (by omega)
  choose w x hx hw using split
  have e (y : Y) (z : Z) : u y ++ w z = x z ++ v y := by
    obtain ⟨s,hs',eq⟩ := he y z
    rw [hx] at eq
    have h := eq_of_append_sep_eq_double (by simp [(hs y z).1, hw z])
      (sep_notMem_of_mem_baseLanguage hs') (l := u y ++ w z) (r := x z ++ v y) (by simpa [List.append_assoc] using eq.symm)
    exact h.1.trans h.2.symm
  have len (y : Y) (z : Z) := congrArg List.length (e y z)
  simp only [List.length_append] at len
  have hu (k : ℕ) : ∃ y, k < (u y).length := by
    let z := Classical.arbitrary Z
    obtain ⟨y,hh⟩ := hy (2*k + (w z).length)
    exact ⟨y, by have := len y z; omega⟩
  have hx' (k : ℕ) : ∃ z, k < (x z).length := by
    let y := Classical.arbitrary Y
    obtain ⟨z,hh⟩ := hm (2*k + (v y).length + 1)
    rw [hx, List.length_append, List.length_append, List.length_singleton] at hh
    exact ⟨z, by have := len y z; omega⟩
  obtain ⟨C,h₁,h₂⟩ := exists_thin_of_append_eq_append u v w x e hu hx'
  exact ⟨C, h₁, fun z => hx z ▸ h₂ z⟩
def colors (i j : ℕ) (p : Term Letter) :=
  ((names p).map Prod.fst).filter (fun k => k == i || k == j)

theorem mem_colors {p : Term Letter} {i j k : ℕ} :
    k ∈ colors i j p ↔ (∃ v ∈ names p, v.1 = k) ∧ (k = i ∨ k = j) := by
  simp [colors]

theorem exists_append_of_colors_eq_append {p : Term Letter} {i j : ℕ} {l r : List ℕ}
    (h : colors i j p = l ++ r) :
    ∃ a b, p = a ++ b ∧ colors i j a = l ∧ colors i j b = r := by
  let f : Symbol Letter → Option ℕ := fun s => match s with
    | .inl _ => none
    | .inr v => if v.1 = i ∨ v.1 = j then some v.1 else none
  have hf (p : Term Letter) : colors i j p = p.filterMap f := by
    induction p with
    | nil => rfl
    | cons s p ih =>
      cases s with
      | inl => exact ih
      | inr v =>
        by_cases h : v.1 = i ∨ v.1 = j
        · simp [colors, names, f, h] at ih ⊢
          exact ih
        · simp [colors, names, f, h] at ih ⊢
          exact ih
  rw [hf] at h
  obtain ⟨a,b,e,ha,hb⟩ := List.filterMap_eq_append_iff.mp h
  exact ⟨a,b,e,by rw [hf, ha],by rw [hf, hb]⟩

def Nested (p : Term Letter) (i j : ℕ) : Prop :=
  ∃ l m r, p = l ++ m ++ r ∧
    (∀ v ∈ names l, v.1 ≠ j) ∧ (∀ v ∈ names m, v.1 ≠ i) ∧ (∀ v ∈ names r, v.1 ≠ j)

theorem nested_or_nested_of_noAlternation {p : Term Letter} {i j : ℕ} (hij : i ≠ j)
    (hn : NoAlternation ((names p).map Prod.fst)) (hi : i ∈ colors i j p) :
    Nested p i j ∨ Nested p j i := by
  obtain ⟨k,before,after,d,hd,eq,hb,ha⟩ :=
    (hn.sublist List.filter_sublist).interval (List.ne_nil_of_mem hi)
  have hk : k = i ∨ k = j := (mem_colors (p := p) (i := i) (j := j) |>.mp (by unfold colors; rw [eq]; simp [List.mem_replicate, hd.ne'])).2
  obtain ⟨s,r,e₁,hs,hr⟩ := exists_append_of_colors_eq_append eq
  obtain ⟨l,m,e₂,hl,hm⟩ := exists_append_of_colors_eq_append hs
  have hleft (v : Variable) (hv : v ∈ names l) (h : v.1 = i ∨ v.1 = j) : v.1 ≠ k := by
    intro he
    exact hb (hl ▸ mem_colors.mpr ⟨⟨v,hv,he⟩,he ▸ h⟩)
  have hright (v : Variable) (hv : v ∈ names r) (h : v.1 = i ∨ v.1 = j) : v.1 ≠ k := by
    intro he
    exact ha (hr ▸ mem_colors.mpr ⟨⟨v,hv,he⟩,he ▸ h⟩)
  have hmid (v : Variable) (hv : v ∈ names m) (h : v.1 = i ∨ v.1 = j) : v.1 = k :=
    (List.mem_replicate.mp (hm ▸ mem_colors.mpr ⟨⟨v,hv,rfl⟩,h⟩)).2
  rw [e₂] at e₁
  rcases hk with rfl | rfl
  · right
    exact ⟨l,m,r,e₁,fun v h e => hleft v h (.inl e) e,
      fun v h e => hij ((hmid v h (.inr e)).symm.trans e),fun v h e => hright v h (.inl e) e⟩
  · left
    exact ⟨l,m,r,e₁,fun v h e => hleft v h (.inr e) e,
      fun v h e => hij (e.symm.trans (hmid v h (.inl e))),fun v h e => hright v h (.inr e) e⟩

def mass (ws : Words) : ℕ := ws.flatten.length

def Large {N : Type} (G : Grammar Letter N) (A : N) : Prop :=
  ∀ k, ∃ ws, G.Derives A ws ∧ k < mass ws

theorem Large.exists_mem_length_gt {N : Type} {G : Grammar Letter N} {A : N} (h : Large G A)
    (k : ℕ) : ∃ ws, G.Derives A ws ∧ ∃ w ∈ ws, k < w.length := by
  obtain ⟨ws,hw,hl⟩ := h (G.arity A * k)
  refine ⟨ws,hw,?_⟩
  by_contra! h'
  have bound (xs : Words) (hx : ∀ w ∈ xs, w.length ≤ k) : xs.flatten.length ≤ xs.length * k := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hx _ (by simp)) (ih (fun w h => hx w (by simp [h])))).trans
        (Nat.add_comm _ _).le
  exact (not_lt_of_ge (by rw [← hw.arity]; exact bound ws h')) hl

variable {N : Type} {G : Grammar Letter N}

abbrev Choice (G : Grammar Letter N) (A : N) := {ws // G.Derives A ws}

theorem Large.nonempty {A : N} (h : Large G A) : Nonempty (Choice G A) := by
  obtain ⟨ws,hw,_⟩ := h 0
  exact ⟨⟨ws,hw⟩⟩

def Covers (A : N) (G : Grammar Letter N) (C : ℕ) : Prop :=
  ∀ ws, G.Derives A ws → ∀ w ∈ ws, Thin C w

theorem exists_covers_of_nested {r : Rule Letter N} {p : Term Letter} (hn : G.WellNested)
    (hr : r ∈ G.rules) (hp : names p = vars r.terms) (hG : G.language = copyLanguage)
    {args : Args} (ha : List.Forall₂ G.Derives r.body args)
    (hs : ∀ bs, List.Forall₂ G.Derives r.body bs → plug p (value bs) ∈ G.language)
    {i j : ℕ} (hi : i < r.body.length) (hj : j < r.body.length)
    (hy : Large G r.body[i]) (hz : Large G r.body[j]) (h : Nested p i j) :
    ∃ C, Covers r.body[i] G C ∧ Covers r.body[j] G C := by
  obtain ⟨l,m,b,rfl,hl,hm,hb⟩ := h
  let Y := Choice G r.body[i]
  let Z := Choice G r.body[j]
  let : Nonempty Y := hy.nonempty
  let : Nonempty Z := hz.nonempty
  let f (y : Y) := value (args.set i y.val)
  let g (z : Z) := value (args.set j z.val)
  let u (y : Y) := plug l (f y)
  let v (y : Y) := plug b (f y)
  let w (z : Z) := plug m (g z)
  have hi' : i < args.length := ha.length_eq ▸ hi
  have hj' : j < args.length := ha.length_eq ▸ hj
  have eq (y : Y) (z : Z) : u y ++ w z ++ v y ∈ copyLanguage := by
    have h' := hs _ (forall₂_set (forall₂_set ha hi y.property) hj z.property)
    rw [hG, plug_append, plug_append] at h'
    have hy' (q : Term Letter) (hq : ∀ v ∈ names q, v.1 ≠ j) :
        plug q (value ((args.set i y.val).set j z.val)) = plug q (f y) :=
      plug_congr (fun a h => by simp [f, value_set (show j < (args.set i y.val).length by simpa using hj'), hq a h])
    have hz' : plug m (value ((args.set i y.val).set j z.val)) = plug m (g z) := by
      apply plug_congr
      intro a h
      simp [g, value_set (show j < (args.set i y.val).length by simpa using hj'), value_set hj', value_set hi', hm a h]
    rw [hy' l hl, hy' b hb, hz'] at h'
    exact h'
  have occurs (k : ℕ) (hk : k < r.body.length) {ws : Words} (hw : G.Derives r.body[k] ws)
      {x : Word} (hx : x ∈ ws) : ∃ d, (k,d) ∈ names (l ++ m ++ b) ∧ getWord ws d = x := by
    obtain ⟨d,hd,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨d, ?_, getD_eq_getElem hd _⟩
    rw [hp]
    have hd' := List.mem_range.mpr (hw.arity ▸ hd : d < G.arity r.body[k])
    have hh := (hn r hr).2.1 k hk
    rw [← hh] at hd'
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hd'
    obtain ⟨ha',ha''⟩ := List.mem_filter.mp ha
    have : a.1 = k := by simpa using ha''
    simpa [← this, ← he] using ha'
  have outer (y : Y) (x : Word) (hx : x ∈ y.val) : x <:+: u y ∨ x <:+: v y := by
    obtain ⟨d,hd,he⟩ := occurs i hi y.property hx
    have hf : f y (i,d) = x := by simp [f, value_set hi', he]
    simp only [names_append, List.mem_append] at hd
    rcases hd with (h|h)|h
    · exact .inl (hf ▸ infix_plug_of_mem_names h (f y))
    · exact (hm _ h rfl).elim
    · exact .inr (hf ▸ infix_plug_of_mem_names h (f y))
  have inner (z : Z) (x : Word) (hx : x ∈ z.val) : x <:+: w z := by
    obtain ⟨d,hd,he⟩ := occurs j hj z.property hx
    have hf : g z (j,d) = x := by simp [g, value_set hj', he]
    simp only [names_append, List.mem_append] at hd
    rcases hd with (h|h)|h
    · exact (hl _ h rfl).elim
    · exact hf ▸ infix_plug_of_mem_names h (g z)
    · exact (hb _ h rfl).elim
  have hu (k : ℕ) : ∃ y, k < (u y).length + (v y).length := by
    obtain ⟨ws,hw,x,hx,he⟩ := hy.exists_mem_length_gt k
    refine ⟨⟨ws,hw⟩,?_⟩
    rcases outer ⟨ws,hw⟩ x hx with h | h
    · exact he.trans_le (h.length_le.trans (Nat.le_add_right ..))
    · exact he.trans_le (h.length_le.trans (Nat.le_add_left ..))
  have hw (k : ℕ) : ∃ z, k < (w z).length := by
    obtain ⟨ws,hw,x,hx,he⟩ := hz.exists_mem_length_gt k
    exact ⟨⟨ws,hw⟩,he.trans_le (inner ⟨ws,hw⟩ x hx).length_le⟩
  obtain ⟨C,hu',hw'⟩ := exists_thin_of_nested u v w eq hu hw
  refine ⟨C, ?_, ?_⟩
  · intro ws h x hx
    rcases outer ⟨ws,h⟩ x hx with h' | h'
    · exact (hu' _).1.of_infix h'
    · exact (hu' _).2.of_infix h'
  · intro ws h x hx
    exact (hw' _).of_infix (inner ⟨ws,h⟩ x hx)

end Mcflwn
