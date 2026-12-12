import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-! Evaluation of right-hand sides and finite substitution for context-free grammars. -/

namespace CesaroCFL

open Function

variable {α β N M : Type}

abbrev t : α → Symbol α N := Symbol.terminal
abbrev nt : N → Symbol α N := Symbol.nonterminal

def yields (S : N → Language α) : List (Symbol α N) → Language α
  | [] => 1
  | .terminal a :: r => ({[a]} : Language α) * yields S r
  | .nonterminal A :: r => S A * yields S r

@[simp] lemma yields_nil (S : N → Language α) : yields S [] = 1 := rfl
@[simp] lemma yields_t (S : N → Language α) (a : α) (r : List (Symbol α N)) :
    yields S (t a :: r) = ({[a]} : Language α) * yields S r := rfl
@[simp] lemma yields_nt (S : N → Language α) (A : N) (r : List (Symbol α N)) :
    yields S (nt A :: r) = S A * yields S r := rfl

@[simp] lemma yields_append (S : N → Language α) (r s : List (Symbol α N)) :
    yields S (r ++ s) = yields S r * yields S s := by
  induction r with
  | nil => simp
  | cons x r ih => cases x <;> simp [ih, mul_assoc]

@[simp] lemma yields_word (S : N → Language α) (w : List α) :
    yields S (w.map t) = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, yields_t, ih]
    ext x
    change (∃ u : List α, u = [a] ∧ ∃ v : List α, v = w ∧ u ++ v = x) ↔ x = a :: w
    simp [eq_comm]

def generatedFrom (G : ContextFreeGrammar α) (A : G.NT) : Language α :=
  {w | G.Derives [nt A] (w.map t)}

lemma derives_of_yields (G : ContextFreeGrammar α) {r : List (Symbol α G.NT)} {w : List α}
    (h : w ∈ yields (generatedFrom G) r) : G.Derives r (w.map t) := by
  induction r generalizing w with
  | nil =>
    have : w = [] := h
    subst w
    rfl
  | cons x r ih =>
    cases x with
    | terminal a =>
      obtain ⟨v, hv, u, hu, rfl⟩ := Language.mem_mul.mp h
      have : v = [a] := hv
      subst v
      exact (ih hu).append_left [t a]
    | nonterminal A =>
      obtain ⟨v, hv, u, hu, rfl⟩ := Language.mem_mul.mp h
      rw [List.map_append]
      exact (ContextFreeGrammar.Derives.append_right hv r).trans
        ((ih hu).append_left (v.map t))

lemma step_of_mem (G : ContextFreeGrammar α) {A : G.NT} {r : List (Symbol α G.NT)}
    (hr : (⟨A, r⟩ : ContextFreeRule α G.NT) ∈ G.rules) {w : List α}
    (hw : w ∈ yields (generatedFrom G) r) : w ∈ generatedFrom G A :=
  (ContextFreeGrammar.Produces.single ⟨⟨A, r⟩, hr, .input_output⟩).trans
    (derives_of_yields G hw)

lemma yields_of_derives (G : ContextFreeGrammar α) (S : G.NT → Language α)
    (hS : ∀ r ∈ G.rules, yields S r.output ≤ S r.input)
    {r s : List (Symbol α G.NT)} (h : G.Derives r s) :
    yields S s ≤ yields S r := by
  induction h with
  | refl => exact fun _ hw => hw
  | tail _ step ih =>
    refine fun w hw => ih ?_
    obtain ⟨R, hR, hstep⟩ := step
    obtain ⟨p, q, rfl, rfl⟩ := hstep.exists_parts
    rw [yields_append, yields_append] at hw ⊢
    simp only [yields_nt, yields_nil, mul_one, mul_assoc] at hw ⊢
    obtain ⟨v, hv, z, hz, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨u, hu, y, hy, rfl⟩ := Language.mem_mul.mp hz
    exact Language.append_mem_mul hv (Language.append_mem_mul (hS R hR hu) hy)

lemma from_le (G : ContextFreeGrammar α) (S : G.NT → Language α)
    (hS : ∀ r ∈ G.rules, yields S r.output ≤ S r.input) (A : G.NT) :
    generatedFrom G A ≤ S A := by
  intro w hw
  have key := yields_of_derives G S hS (show G.Derives [nt A] (w.map t) from hw)
  rw [yields_word, yields_nt, yields_nil, mul_one] at key
  exact key (show w ∈ ({w} : Language α) by rfl)

/-- Replacing each terminal by a word in its associated language. -/
def substWord (H : α → Language β) : List α → Language β
  | [] => 1
  | a :: w => H a * substWord H w

@[simp] lemma substWord_nil (H : α → Language β) : substWord H [] = 1 := rfl
@[simp] lemma substWord_cons (H : α → Language β) (a : α) (w : List α) :
    substWord H (a :: w) = H a * substWord H w := rfl

@[simp] lemma substWord_append (H : α → Language β) (v w : List α) :
    substWord H (v ++ w) = substWord H v * substWord H w := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, mul_assoc]

def substitute (L : Language α) (H : α → Language β) : Language β :=
  {w | ∃ v ∈ L, w ∈ substWord H v}

private def mapSym (f : N → M) (v : α → Symbol β M) : Symbol α N → Symbol β M
  | .terminal a => v a
  | .nonterminal A => nt (f A)

lemma yields_rename (S : M → Language α) (f : N → M) (r : List (Symbol α N)) :
    yields S (r.map (mapSym f t)) =
      yields (S ∘ f) r := by
  induction r with
  | nil => rfl
  | cons x r ih => cases x <;> simp [ih, mapSym, Function.comp_def]

private def mapRule (f : N → M) (v : α → Symbol β M) (r : ContextFreeRule α N) :
    ContextFreeRule β M :=
  ⟨f r.input, r.output.map (mapSym f v)⟩

private lemma map_derives {G : ContextFreeGrammar α} {K : ContextFreeGrammar β}
    (f : G.NT → K.NT) (v : α → Symbol β K.NT)
    (hr : ∀ r ∈ G.rules, mapRule f v r ∈ K.rules)
    {p q : List (Symbol α G.NT)} (h : G.Derives p q) :
    K.Derives (p.map (mapSym f v)) (q.map (mapSym f v)) := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    apply ih.trans_produces
    obtain ⟨r, hmem, h⟩ := step
    refine ⟨mapRule f v r, hr r hmem, ?_⟩
    obtain ⟨p, q, rfl, rfl⟩ := h.exists_parts
    simp only [List.map_append, List.map_cons, List.map_nil]
    apply (ContextFreeRule.rewrites_iff).mpr
    exact ⟨p.map (mapSym f v), q.map (mapSym f v), rfl, rfl⟩

private lemma yields_subst (G : ContextFreeGrammar α) (H : α → Language β)
    (K : ContextFreeGrammar β) (f : G.NT → K.NT) (g : α → K.NT)
    (S : K.NT → Language β)
    (hf : ∀ A, S (f A) = substitute (generatedFrom G A) H) (hg : ∀ a, S (g a) = H a)
    (r : List (Symbol α G.NT)) :
    yields S (r.map (mapSym f (nt ∘ g))) = substitute (yields (generatedFrom G) r) H := by
  induction r with
  | nil =>
    ext w
    change w ∈ (1 : Language β) ↔ ∃ v ∈ (1 : Language α), w ∈ substWord H v
    simp
  | cons x r ih =>
    cases x with
    | terminal a =>
      simp only [List.map_cons, mapSym, Function.comp_apply, yields_nt, hg, ih, yields_t]
      ext w
      change w ∈ H a * substitute (yields (generatedFrom G) r) H ↔
        ∃ v ∈ ({[a]} : Language α) * yields (generatedFrom G) r, w ∈ substWord H v
      simp only [Language.mem_mul, substitute]
      constructor
      · rintro ⟨x, hx, y, ⟨v, hv, hy⟩, rfl⟩
        exact ⟨a :: v, ⟨[a], rfl, v, hv, rfl⟩, Language.append_mem_mul hx hy⟩
      · rintro ⟨_, ⟨_, rfl, v, hv, rfl⟩, hw⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
        exact ⟨x, hx, y, ⟨v, hv, hy⟩, rfl⟩
    | nonterminal A =>
      simp only [List.map_cons, mapSym, yields_nt, hf, ih]
      ext w
      change w ∈ substitute (generatedFrom G A) H * substitute (yields (generatedFrom G) r) H ↔
        ∃ v ∈ generatedFrom G A * yields (generatedFrom G) r, w ∈ substWord H v
      simp only [Language.mem_mul, substitute]
      constructor
      · rintro ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, rfl⟩
        exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, by simpa using Language.append_mem_mul hx hy⟩
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, hw⟩
        rw [substWord_append] at hw
        obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
        exact ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, rfl⟩

protected theorem _root_.Language.IsContextFree.substitute [Fintype α] {L : Language α}
    (hL : L.IsContextFree) (H : α → Language β) (hH : ∀ a, (H a).IsContextFree) :
    (CesaroCFL.substitute L H).IsContextFree := by
  classical
  obtain ⟨G, rfl⟩ := hL
  choose K hK using hH
  let N := G.NT ⊕ (Σ a, (K a).NT)
  let f : G.NT → N := Sum.inl
  let e (a : α) : (K a).NT → N := fun A => Sum.inr ⟨a, A⟩
  let g (a : α) : N := e a (K a).initial
  let C : ContextFreeGrammar β :=
    ⟨N, f G.initial, G.rules.image (mapRule f (nt ∘ g)) ∪
      Finset.univ.biUnion (fun a => (K a).rules.image (mapRule (e a) t))⟩
  have hG (r) (hr : r ∈ G.rules) : mapRule f (nt ∘ g) r ∈ C.rules :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)
  have hC (a) (r) (hr : r ∈ (K a).rules) : mapRule (e a) t r ∈ C.rules :=
    Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hr⟩
  refine ⟨C, Language.ext fun w => ⟨?_, ?_⟩⟩
  · intro hw
    let S : C.NT → Language β := Sum.elim (fun A => CesaroCFL.substitute (generatedFrom G A) H)
      fun p => generatedFrom (K p.1) p.2
    have hs : ∀ r ∈ C.rules, yields S r.output ≤ S r.input := by
      intro r hr
      change r ∈ G.rules.image (mapRule f (nt ∘ g)) ∪
        Finset.univ.biUnion (fun a => (K a).rules.image (mapRule (e a) t)) at hr
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hr
        change yields S _ ≤ CesaroCFL.substitute (generatedFrom G R.input) H
        simp only [mapRule]
        rw [yields_subst G H C f g S (fun _ => rfl) (fun a => hK a)]
        rintro w ⟨v, hv, hw⟩
        exact ⟨v, step_of_mem G hR hv, hw⟩
      · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hr
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp ha
        change yields S _ ≤ generatedFrom (K a) R.input
        simp only [mapRule]
        rw [yields_rename S (e a)]
        exact fun _ hw => step_of_mem (K a) hR hw
    exact from_le C S hs C.initial hw
  · rintro ⟨v, hv, hw⟩
    have hd := map_derives (G := G) (K := C) f (nt ∘ g) hG (show G.Derives [nt G.initial] (v.map t) from hv)
    change C.Derives [nt C.initial] (w.map t)
    apply hd.trans
    rw [List.map_map]
    apply derives_of_yields
    have hg' (a : α) : H a ≤ generatedFrom C (g a) := by
      rw [← hK a]
      intro z hz
      have h := map_derives (G := K a) (K := C) (e a) t (hC a)
        (show (K a).Derives [nt (K a).initial] (z.map t) from hz)
      change C.Derives [nt (g a)] (z.map t)
      simpa [List.map_map, Function.comp_def, mapSym] using h
    clear hd hv
    induction v generalizing w with
    | nil => exact hw
    | cons a v ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
      exact Language.append_mem_mul (hg' a hx) (ih y hy)

@[simp] lemma substitute_singleton (v : List α) (H : α → Language β) :
    substitute ({v} : Language α) H = substWord H v := by
  ext w
  change (∃ u : List α, u = v ∧ w ∈ substWord H u) ↔ _
  simp

lemma isContextFree_coe_finset (W : Finset (List α)) : Language.IsContextFree (W : Set (List α)) := by
  classical
  let G : ContextFreeGrammar α := ⟨Unit, (), W.image (fun w => ⟨(), w.map t⟩)⟩
  let S : Unit → Language α := fun _ => (↑W : Set (List α))
  refine ⟨G, Language.ext fun w => ⟨?_, ?_⟩⟩
  · intro h
    change w ∈ S ()
    apply from_le G S ?_ () h
    intro r hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
    change yields S (v.map t) ≤ S ()
    rw [yields_word]
    intro u hu
    have he : u = v := hu
    exact he ▸ hv
  · intro hw
    apply step_of_mem G (A := ()) (r := w.map t)
    · exact Finset.mem_image_of_mem _ hw
    · rw [yields_word]
      rfl

lemma isContextFree_singleton (w : List α) : ({w} : Language α).IsContextFree := by
  classical
  change Language.IsContextFree (Set.singleton w)
  exact (congrArg (fun S : Set (List α) => Language.IsContextFree S)
    (Finset.coe_singleton w)).mp (isContextFree_coe_finset ({w} : Finset (List α)))

protected lemma _root_.Language.IsContextFree.mul {L K : Language α}
    (hL : L.IsContextFree) (hK : K.IsContextFree) :
    (L * K).IsContextFree := by
  let H : Bool → Language α := fun b => if b then K else L
  have h := (isContextFree_singleton [false, true]).substitute H (by
    intro b; cases b <;> simpa [H])
  simpa [H] using h

protected lemma _root_.Language.IsContextFree.add {L K : Language α}
    (hL : L.IsContextFree) (hK : K.IsContextFree) :
    (L + K).IsContextFree := by
  let H : Bool → Language α := fun b => if b then K else L
  have h := (isContextFree_coe_finset ({[false], [true]} : Finset (List Bool))).substitute H (by
    intro b; cases b <;> simpa [H])
  let C : Language Bool := (↑({[false], [true]} : Finset (List Bool)) : Set (List Bool))
  suffices substitute C H = L + K by rwa [this] at h
  apply Language.ext
  intro w
  change (∃ v ∈ ({[false], [true]} : Finset (List Bool)), w ∈ substWord H v) ↔ _
  simp [Finset.mem_insert, Language.mem_add, H]

protected lemma _root_.Language.IsContextFree.kstar {L : Language α} (hL : L.IsContextFree) :
    (KStar.kstar L).IsContextFree := by
  let G : ContextFreeGrammar Unit := ⟨Unit, (), {⟨(), []⟩, ⟨(), [t (), nt ()]⟩}⟩
  have hu : (⊤ : Language Unit).IsContextFree := by
    refine ⟨G, top_unique ?_⟩
    intro w _
    change w ∈ generatedFrom G ()
    induction w with
    | nil => exact step_of_mem G (r := []) (by simp [G]) rfl
    | cons x w ih =>
      cases x
      exact step_of_mem G (r := [t (), nt ()]) (by simp [G])
        (by simpa using Language.append_mem_mul (show [()] ∈ ({[()]} : Language Unit) by rfl) (ih trivial))
  have hs := hu.substitute (fun _ => L) fun _ => hL
  suffices substitute (⊤ : Language Unit) (fun _ => L) = KStar.kstar L by rwa [this] at hs
  apply Language.ext
  intro w
  constructor
  · rintro ⟨v, _, hw⟩
    induction v generalizing w with
    | nil =>
      have he : w = [] := hw
      subst w
      exact Language.nil_mem_kstar L
    | cons a v ih =>
      obtain ⟨u, hu, z, hz, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨l, rfl, hl⟩ := ih z trivial hz
      exact Language.join_mem_kstar (L := u :: l) (by simpa using And.intro hu hl)
  · rintro ⟨l, rfl, hl⟩
    refine ⟨l.map (fun _ => ()), trivial, ?_⟩
    induction l with
    | nil => rfl
    | cons v l ih =>
      exact Language.append_mem_mul (hl v (by simp))
        (ih (fun u hu => hl u (List.mem_cons_of_mem v hu)))

lemma substitute_singleton_words (L : Language α) (f : α → List β) :
    substitute L (fun a => {f a}) = (List.flatMap f) '' L := by
  have h (v : List α) : substWord (fun a => ({f a} : Language β)) v = {v.flatMap f} := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      rw [substWord_cons, ih]
      ext w
      change (∃ u : List β, u = f a ∧ ∃ z : List β, z = v.flatMap f ∧ u ++ z = w) ↔
        w = f a ++ v.flatMap f
      simp [eq_comm]
  apply Language.ext
  intro w
  change (∃ v ∈ L, w ∈ substWord (fun a => {f a}) v) ↔ ∃ v ∈ L, v.flatMap f = w
  simp_rw [h]
  change (∃ v ∈ L, w = v.flatMap f) ↔ _
  simp [eq_comm]

protected theorem _root_.Language.IsContextFree.flatMap [Fintype α] {L : Language α}
    (h : L.IsContextFree) (f : α → List β) :
    Language.IsContextFree ((List.flatMap f) '' L) := by
  rw [← substitute_singleton_words]
  exact h.substitute _ (fun a => isContextFree_singleton (f a))

end CesaroCFL
