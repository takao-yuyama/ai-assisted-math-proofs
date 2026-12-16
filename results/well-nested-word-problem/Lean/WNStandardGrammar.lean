import KanazawaSalvati.NestedOrder
import Mathlib.Data.List.Sigma
import ThreeTreeGrammarFormat

/-! Translate the list-of-terms syntax to the finite, position-indexed production
tables used by the surface-group development. Both derivation relations are
preserved; unused child components are allowed. -/
namespace WellNestedWordProblem.StandardGrammar
open WellNestedMCFG
open WellNestedWordProblem.ThreeTree.Standard (Production)
variable {T N : Type}

/-- All formal variables of a rule body occur at most once in its inventory. -/
private theorem body_nodup (arity : N → Nat) (body : List N) :
    (bodyVariables arity body).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    exact List.nodup_range.map (fun _ _ h => congrArg Prod.snd h)
  · apply (List.pairwise_map.mp (List.nodup_zipIdx_map_snd body)).imp
    intro a b diff v ha hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨l, _, eq⟩ := List.mem_map.mp hb
    exact diff (congrArg Prod.fst eq.symm)

private theorem vars_nodup {p : Rule T N} {arity} (h : p.Valid arity) :
    (vars p.terms).Nodup := by
  obtain ⟨_, perm, sub⟩ := h.2
  exact perm.nodup (sub.nodup (body_nodup arity p.body))

private theorem variable_mem {p : Rule T N} (i : Fin p.terms.length)
    (j : Fin p.terms[i.val].length) {v : Variable} (h : p.terms[i.val][j.val] = .inr v) :
    v ∈ vars p.terms := by
  apply List.mem_filterMap.mpr
  exact ⟨.inr v, List.mem_flatten.mpr ⟨_, List.getElem_mem .., h ▸ List.getElem_mem ..⟩, rfl⟩

private def cell (p : Rule T N) {arity} (h : p.Valid arity) (i : Fin p.terms.length)
    (j : Fin p.terms[i.val].length) : T ⊕ (Fin p.body.length × Nat) :=
  match eq : p.terms[i.val][j.val] with
  | .inl a => .inl a
  | .inr v => .inr (⟨v.1, mem_bodyVariables_lt arity p.body (h.2.subset (variable_mem i j eq))⟩, v.2)

@[reducible] def compile (p : Rule T N) {arity} (h : p.Valid arity) : Production N T where
  head := p.head
  n := p.body.length
  child i := p.body[i.val]
  r := p.terms.length
  width i := p.terms[i.val].length
  cell := cell p h

private theorem uncast_cell (p : Rule T N) {arity} (h : p.Valid arity) (i j) :
    ((cell p h i j).map id (fun x => (x.1.val,x.2))) = p.terms[i.val][j.val] := by
  unfold cell
  split <;> rename_i x hx <;> exact hx.symm

theorem compile_linear (p : Rule T N) {arity} (h : p.Valid arity) : (compile p h).Linear := by
  let R (s t : Symbol T) := ∀ v : Variable, s = .inr v → t = .inr v → False
  have distinct : p.terms.flatten.Pairwise R :=
    (List.pairwise_filterMap.mp (vars_nodup h)).imp (by
      intro x y hyp v hx hy
      subst x; subst y
      exact hyp v rfl v rfl rfl)
  obtain ⟨inRow, across⟩ := List.pairwise_flatten.mp distinct
  rintro ⟨i,j⟩ ⟨i',j'⟩ a e e'
  have orig (r c) (eq : (compile p h).cell r c = .inr a) :
      p.terms[r.val][c.val] = .inr (a.1.val,a.2) := by
    rw [← uncast_cell p h r c]
    change ((compile p h).cell r c).map _ _ = _
    rw [eq]; rfl
  have x := orig i j e
  have y := orig i' j' e'
  rcases lt_trichotomy i.val i'.val with lt | eq | gt
  · exact False.elim (List.pairwise_iff_getElem.mp across _ _ i.isLt i'.isLt lt
      _ (List.getElem_mem ..) _ (List.getElem_mem ..) _ x y)
  · obtain rfl : i = i' := Fin.ext eq
    have pair := List.pairwise_iff_getElem.mp (inRow p.terms[i.val] (List.getElem_mem i.isLt))
    have eqj : j.val = j'.val := by
      rcases lt_trichotomy j.val j'.val with a | a | a
      · exact False.elim (pair _ _ j.isLt j'.isLt a _ x y)
      · exact a
      · exact False.elim (pair _ _ j'.isLt j.isLt a _ y x)
    obtain rfl : j = j' := Fin.ext eqj
    rfl
  · exact False.elim (List.pairwise_iff_getElem.mp across _ _ i'.isLt i.isLt gt
      _ (List.getElem_mem ..) _ (List.getElem_mem ..) _ y x)

def rows (ws : Tuple T) : WellNestedWordProblem.WellNestedInsertion.Tuple T := fun j => ws.getD j []

private theorem eval_eq (p : Rule T N) {arity} (valid : p.Valid arity)
    (args : List (Tuple T)) (f : Fin p.body.length → WellNestedWordProblem.WellNestedInsertion.Tuple T)
    (agree : ∀ i, f i = rows (args.getD i.val [])) :
    (compile p valid).eval f = rows (evalTerms args p.terms) := by
  funext i
  by_cases hi : i < p.terms.length
  · simp only [Production.eval, compile, rows, evalTerms,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    split <;> try contradiction
    let term := p.terms[i]
    calc
      _ = (List.finRange term.length).flatMap
          (fun j => evalSymbol args term[j.val]) := by
            apply List.flatMap_congr
            intro j _
            have original := uncast_cell p valid ⟨i,hi⟩ j
            simp only [Production.token]
            cases eq : cell p valid ⟨i,hi⟩ j with
            | inl t =>
              rw [eq] at original
              change _ = evalSymbol args p.terms[i][j.val]
              rw [← original]
              simp [evalSymbol]
            | inr ref =>
              rw [eq] at original
              change _ = evalSymbol args p.terms[i][j.val]
              rw [← original]
              simpa [eq, evalSymbol, rows] using congrFun (agree ref.1) ref.2
      _ = term.flatMap (evalSymbol args) := by
        conv_rhs => rw [← List.ofFn_getElem (xs := term), List.ofFn_eq_map]
        rw [List.flatMap_map]
  · simp [Production.eval, hi, rows, evalTerms, List.getD_eq_getElem?_getD]

noncomputable def table (G : Grammar T N) : List (Production N T) := by
  classical
  letI := G.rules_finite.fintype
  exact (Finset.univ : Finset G.rules).toList.map fun p => compile p.val (G.valid _ p.property)

private theorem mem_table (G : Grammar T N) (r : Production N T) :
    r ∈ table G ↔ ∃ (p : Rule T N) (hp : p ∈ G.rules), compile p (G.valid _ hp) = r := by
  classical
  unfold table
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, Subtype.exists]

theorem to_standard (G : Grammar T N) {A ws} (h : G.Derives A ws) :
    WellNestedWordProblem.ThreeTree.Standard.Derives (table G) A (rows ws) := by
  refine Grammar.Derives.rec
    (motive_1 := fun A ws _ => WellNestedWordProblem.ThreeTree.Standard.Derives (table G) A (rows ws))
    (motive_2 := fun As args _ =>
      List.Forall₂ (fun A ws => WellNestedWordProblem.ThreeTree.Standard.Derives (table G) A (rows ws)) As args)
    ?_ .nil (fun _ _ ih ihs => .cons ih ihs) h
  intro p hp args _ ih
  let f (i : Fin p.body.length) := rows (args.getD i.val [])
  rw [← eval_eq p (G.valid _ hp) args f (fun _ => rfl)]
  refine .node (compile p (G.valid _ hp)) ((mem_table G _).mpr ⟨p,hp,rfl⟩) f ?_
  intro i
  have bound : i.val < args.length := ih.length_eq ▸ i.isLt
  simpa only [compile, f, List.get_eq_getElem, ← List.getElem_eq_getD (h := bound)] using ih.get i.isLt bound

theorem of_standard (G : Grammar T N) {A f} (h : WellNestedWordProblem.ThreeTree.Standard.Derives (table G) A f) :
    ∃ ws, G.Derives A ws ∧ f = rows ws := by
  induction h with
  | node r hr children _ ih =>
    obtain ⟨p,hp,rfl⟩ := (mem_table G r).mp hr
    choose ws child eq using ih
    change Fin p.body.length → _ at ws
    let args := List.ofFn ws
    have agree (i : Fin p.body.length) : children i = rows (args.getD i.val []) := by
      have bnd : i.val < args.length := by simpa only [args, List.length_ofFn] using i.isLt
      rw [← List.getElem_eq_getD (h := bnd)]
      simpa [args] using eq i
    refine ⟨evalTerms args p.terms, .step p hp args ?_, eval_eq p _ args children agree⟩
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [args], ?_⟩
    intro i hi hj
    simpa [args,compile] using child ⟨i,hi⟩

theorem language_iff (G : Grammar T N) (w : List T) :
    WellNestedWordProblem.ThreeTree.Standard.Language (table G) G.start w ↔ w ∈ G.language := by
  constructor
  · rintro ⟨f,h,hw⟩
    obtain ⟨ws, hws, rfl⟩ := of_standard G h
    have len := hws.arity.trans G.start_arity
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp len
    have eq : u = w := hw
    exact eq ▸ hws
  · intro h
    exact ⟨_, to_standard G h, rfl⟩

theorem standard_of_finite [Fintype N] (G : Grammar T N) :
    WellNestedWordProblem.ThreeTree.Standard.HasMCFG G.language := by
  classical
  refine ⟨N, Finset.univ.toList, table G, G.start, by simp, ?_, language_iff G⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := (mem_table _ _).mp hr
  exact compile_linear p (G.valid _ hp)

theorem standard_of_wellNested {L : Language T} (h : IsWellNestedMCFL L) :
    WellNestedWordProblem.ThreeTree.Standard.HasMCFG L := by
  obtain ⟨_, G, _, rfl⟩ := h
  exact standard_of_finite G

#print axioms standard_of_wellNested

end WellNestedWordProblem.StandardGrammar
