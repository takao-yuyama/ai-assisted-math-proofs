import KanazawaSalvati.MainResults
import Mathlib.Data.Set.Finite.Lattice

/-! Terminal homomorphisms and finite fibers of letter projections for the
Kanazawa–Salvati grammar. Each rule retains exactly its variable string. -/
namespace WNPlane
open WellNestedMCFG

variable {A B C N : Type*}

def sub (f : A → List B) : Symbol A → Term B
  | .inl a => (f a).map .inl
  | .inr v => [.inr v]

def subTerms (f : A → List B) (ts : List (Term A)) := ts.map (List.flatMap (sub f))

def subRule (f : A → List B) (p : Rule A N) : Rule B N :=
  ⟨p.head, p.body, subTerms f p.terms⟩

theorem subVars (f : A → List B) (ts : List (Term A)) : vars (subTerms f ts) = vars ts := by
  unfold vars subTerms
  rw [WellNestedWordProblem.MCFG.Regroup.flatten_map_flatMap]
  induction ts.flatten with
  | nil => rfl
  | cons s t ih =>
    cases s <;> simp [sub, List.filterMap_map, ih]

theorem getD_map (f : A → B) (l : List A) (i : ℕ) (a : A) :
    (l.map f).getD i (f a) = f (l.getD i a) := by
  simp [List.getD_eq_getElem?_getD]

theorem evalSub (f : A → List B) (args : List (Tuple A)) (ts : List (Term A)) :
    evalTerms (args.map (List.map (List.flatMap f))) (subTerms f ts) =
       (evalTerms args ts).map (List.flatMap f) := by
  simp only [evalTerms, subTerms, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  cases s with
  | inl a => simp [sub,evalSymbol,List.flatMap_map]
  | inr v =>
    obtain ⟨i,j⟩ := v
    simp only [sub,evalSymbol,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change ((args.map (List.map (List.flatMap f))).getD i ((List.map (List.flatMap f)) [])).getD j [] = _
    rw [getD_map]
    exact getD_map (List.flatMap f) _ j []

def imageGrammar (G : Grammar A N) (f : A → List B) : Grammar B N where
  arity := G.arity
  arity_pos := G.arity_pos
  start := G.start
  start_arity := G.start_arity
  rules := subRule f '' G.rules
  rules_finite := G.rules_finite.image _
  valid := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨by simpa [subRule,subTerms] using (G.valid p hp).1,by simpa only [subRule,subVars] using (G.valid p hp).2⟩

theorem imageWN (G : Grammar A N) (wn : G.WellNested) (f : A → List B) :
    (imageGrammar G f).WellNested := by
  rintro _ ⟨p,hp,rfl⟩
  simpa only [imageGrammar, subRule,Rule.WellNested,subVars] using wn p hp

theorem image_forward (G : Grammar A N) (f : A → List B)
    {n : N} {ws : Tuple A} (h : G.Derives n ws) :
    (imageGrammar G f).Derives n (ws.map (List.flatMap f)) := by
  refine Grammar.Derives.rec
    (motive_1 := fun n ws _ => (imageGrammar G f).Derives n (ws.map (List.flatMap f)))
    (motive_2 := fun ns args _ => List.Forall₂ (imageGrammar G f).Derives ns (args.map (List.map (List.flatMap f))))
    ?_ .nil (fun _ _ a b => .cons a b) h
  intro p hp args _ ih
  rw [←evalSub]
  exact Grammar.Derives.step (G := imageGrammar G f) (subRule f p) ⟨p,hp,rfl⟩ _ ih

theorem image_back (G : Grammar A N) (f : A → List B)
    {n : N} {ws : Tuple B} (h : (imageGrammar G f).Derives n ws) :
    ∃ xs, G.Derives n xs ∧ xs.map (List.flatMap f) = ws := by
  refine Grammar.Derives.rec
    (motive_1 := fun n ws _ => ∃ xs, G.Derives n xs ∧ xs.map (List.flatMap f) = ws)
    (motive_2 := fun ns args _ => ∃ as_, List.Forall₂ G.Derives ns as_ ∧ as_.map (List.map (List.flatMap f)) = args)
    ?_ ⟨[],.nil,rfl⟩ ?_ h
  · rintro _ ⟨p,hp,rfl⟩ _ _ ⟨as_,hs,rfl⟩
    exact ⟨_,.step p hp as_ hs,(evalSub f _ _).symm⟩
  · rintro _ _ _ _ _ _ ⟨ws,hw,rfl⟩ ⟨args,ha,rfl⟩
    exact ⟨ws::args,.cons hw ha,rfl⟩

theorem image_language (G : Grammar A N) (f : A → List B) :
    (imageGrammar G f).language = List.flatMap f '' G.language := by
  ext w
  constructor
  · intro hw
    obtain ⟨xs,hd,he⟩ := image_back G f hw
    obtain ⟨v,rfl,eq⟩ := List.map_eq_singleton_iff.mp he
    exact ⟨v,hd,eq⟩
  · rintro ⟨v,hv,rfl⟩
    exact image_forward _ _ hv

theorem image_closed {L : Language A} (h : IsWellNestedMCFL L) (f : A → List B) :
    IsWellNestedMCFL (List.flatMap f '' L) := by
  obtain ⟨n,G,wn,rfl⟩ := h
  exact ⟨n,imageGrammar G f,imageWN _ wn _,image_language G f⟩

/-- A list map with finite letter fibers also has finite word fibers. -/
theorem list_fiber {f : A→B} (hf : ∀ b, {a | f a = b}.Finite) (ys : List B) :
    {xs : List A | xs.map f = ys}.Finite := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    apply (((hf y).prod ih).image (fun z : A × List A => z.1 :: z.2)).subset
    rintro xs hx
    cases xs with
    | nil => cases hx
    | cons a as_ =>
      obtain ⟨h1,h2⟩ := List.cons.inj hx
      exact ⟨(a,as_),⟨h1,h2⟩,rfl⟩

end WNPlane
