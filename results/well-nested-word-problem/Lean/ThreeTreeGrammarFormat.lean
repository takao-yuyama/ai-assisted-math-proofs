import ThreeTreeGroup

/-! Ordinary finite MCFG productions, with terminals and argument references mixed in
each output row. A normalization theorem translates them into the literal-child
format of WellNestedInsertion.Raw and proves equality of the two generated languages. -/

namespace WellNestedWordProblem.ThreeTree
namespace Standard
open WellNestedWordProblem.WellNestedInsertion

/-- A finite table with r output rows. Column counts are allowed to differ. -/
structure Production (N T : Type) where
  head : N
  n : Nat
  child : Fin n→N
  r : Nat
  width : Fin r→Nat
  cell : (i : Fin r)→Fin (width i)→Sum T (Fin n×Nat)

abbrev Production.Pos (p : Production N T) := Sigma (fun i : Fin p.r => Fin (p.width i))
abbrev Production.Port (p : Production N T) := Sum (Fin p.n) p.Pos

def Production.Linear (p : Production N T) : Prop :=
  ∀ (u v : p.Pos) (a : Fin p.n×Nat), p.cell u.1 u.2=.inr a → p.cell v.1 v.2=.inr a → u=v

def Production.token (p : Production N T) (args : Fin p.n→Tuple T) (i : Fin p.r) (j : Fin (p.width i)) : Word T :=
  match p.cell i j with | .inl t => [t] | .inr ref => args ref.1 ref.2

def Production.eval (p : Production N T) (args : Fin p.n→Tuple T) (i : Nat) : Word T :=
  if hi : i<p.r then (List.finRange (p.width ⟨i,hi⟩)).flatMap (p.token args ⟨i,hi⟩) else []

inductive Derives (rules : List (Production N T)) : N→Tuple T→Prop where
  | node (p : Production N T) (mem : p∈rules) (args : Fin p.n→Tuple T)
      (children : ∀i, Derives rules (p.child i) (args i)) : Derives rules p.head (p.eval args)

def Language (rules : List (Production N T)) (start : N) (w : Word T) :=
  ∃xs, Derives rules start xs ∧ xs 0=w

def Production.ports (p : Production N T) : List p.Port :=
  (List.finRange p.n).map Sum.inl ++ (List.finRange p.r).flatMap
    (fun i => (List.finRange (p.width i)).map (fun j => .inr ⟨i,j⟩))

theorem Production.has_port (p : Production N T) (x : p.Port) : x∈p.ports := by
  cases x with
  | inl u => exact List.mem_append_left _ (List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩)
  | inr u =>
    obtain ⟨i,j⟩ := u
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)

private theorem Production.has_index (p : Production N T) (x : p.Port) :
    ∃ i : Fin p.ports.length, p.ports[i.val]=x := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (p.has_port x)
  exact ⟨⟨i,hi⟩,e⟩

noncomputable def Production.number (p : Production N T) (x : p.Port) : Fin p.ports.length :=
  Classical.choose (p.has_index x)

theorem Production.decode (p : Production N T) (x : p.Port) : p.ports[(p.number x).val] = x :=
  Classical.choose_spec (p.has_index x)

theorem Production.number_inj (p : Production N T) {u v : p.Port} (eq : p.number u=p.number v) : u=v := by
  calc u = p.ports[(p.number u).val] := (p.decode u).symm
       _ = p.ports[(p.number v).val] := congrArg (fun i : Fin p.ports.length => p.ports[i.val]) eq
       _ = v := p.decode v

noncomputable def Production.ref (p : Production N T) (u : p.Pos) : Fin p.ports.length×Nat :=
  match p.cell u.1 u.2 with
  | .inl _ => (p.number (.inr u),0)
  | .inr v => (p.number (.inl v.1),v.2)

def Production.slot (p : Production N T) (defaultLetter : T) (x : p.Port) : Slot N T :=
  match x with
  | .inl i => .name (p.child i)
  | .inr u => .literal (match p.cell u.1 u.2 with | .inl t => t | .inr _ => defaultLetter)

@[reducible] noncomputable def Production.compile (p : Production N T) (defaultLetter : T) : Rule N T where
  head := p.head
  n := p.ports.length
  child i := p.slot defaultLetter p.ports[i.val]
  output := (List.finRange p.r).map (fun i => (List.finRange (p.width i)).map (fun j => p.ref ⟨i,j⟩))

theorem Production.ref_inj (p : Production N T) (lin : p.Linear) {u v : p.Pos} (eq : p.ref u=p.ref v) : u=v := by
  cases e : p.cell u.1 u.2 with
  | inl a =>
    cases f : p.cell v.1 v.2 with
    | inl b =>
      simp only [ref,e,f,Prod.mk.injEq] at eq
      exact Sum.inr.inj (p.number_inj eq.1)
    | inr b =>
      simp only [ref,e,f,Prod.mk.injEq] at eq
      have := p.number_inj eq.1
      contradiction
  | inr a =>
    cases f : p.cell v.1 v.2 with
    | inl b =>
      simp only [ref,e,f,Prod.mk.injEq] at eq
      have := p.number_inj eq.1
      contradiction
    | inr b =>
      simp only [ref,e,f,Prod.mk.injEq] at eq
      have ab : a=b := Prod.ext (Sum.inl.inj (p.number_inj eq.1)) eq.2
      exact lin u v a e (f.trans (congrArg Sum.inr ab.symm))

theorem Production.refs_row (p : Production N T) (t : T) (i : Nat) :
    (p.compile t).refs i = if hi : i<p.r then
      (List.finRange (p.width ⟨i,hi⟩)).map (fun j => p.ref ⟨⟨i,hi⟩,j⟩) else [] := by
  by_cases hi : i<p.r
  · simp [Rule.refs,compile,List.getD_eq_getElem?_getD,hi]
    have eq : (List.finRange p.r)[i]'(by simpa using hi) = (⟨i,hi⟩ : Fin p.r) := by apply Fin.ext; simp
    rw [eq]
  · simp [Rule.refs,compile,List.getD_eq_getElem?_getD,hi]

theorem Production.compile_linear (p : Production N T) (t : T) (lin : p.Linear) : (p.compile t).Linear := by
  constructor
  · intro i
    rw [refs_row]
    split <;> rename_i hi
    · apply List.pairwise_map.mpr
      apply (List.nodup_finRange _).imp
      intro x y diff eq
      have identical := p.ref_inj lin eq
      exact diff (Fin.ext (congrArg (fun u : p.Pos => u.2.val) identical))
    · simp
  · intro i j diff v mi mj
    rw [refs_row] at mi mj
    split at mi <;> rename_i hi
    · split at mj <;> rename_i hj
      · obtain ⟨x,_,ex⟩ := List.mem_map.mp mi
        obtain ⟨y,_,ey⟩ := List.mem_map.mp mj
        have same := p.ref_inj lin (ex.trans ey.symm)
        exact diff (congrArg (fun u : p.Pos => u.1.val) same)
      · simp at mj
    · simp at mi

noncomputable def Production.extend (p : Production N T) (t : T) (args : Fin p.n→Tuple T) (z : Fin p.ports.length) : Tuple T :=
  match p.ports[z.val] with
  | .inl i => args i
  | .inr u => single [match p.cell u.1 u.2 with | .inl x => x | .inr _ => t]

theorem Production.eval_correct (p : Production N T) (t : T) (args : Fin p.n→Tuple T)
    (values : Fin p.ports.length→Tuple T)
    (inVar : ∀i, values (p.number (.inl i)) = args i)
    (inLetter : ∀u : p.Pos, ∀x, p.cell u.1 u.2=.inl x → values (p.number (.inr u)) 0=[x]) :
    (p.compile t).eval values=p.eval args := by
  funext i
  unfold Rule.eval Production.eval
  rw [refs_row]
  split <;> rename_i hi
  · rw [List.flatMap_map]
    apply Witness.flat_eq
    intro j _
    let pos : p.Pos := ⟨⟨i,hi⟩,j⟩
    cases e : p.cell ⟨i,hi⟩ j with
    | inl x =>
      have l := inLetter pos x e
      simpa [Function.comp_def,ref,token,e,pos] using l
    | inr a =>
      have v := congrFun (inVar a.1) a.2
      simpa [Function.comp_def,ref,token,e] using v
  · rfl

def Meaning (rs : List (Production N T)) (s : Slot N T) (xs : Tuple T) : Prop :=
  match s with | .name n => Derives rs n xs | .literal t => xs=single [t]

theorem encode_derivation {rs : List (Production N T)} {n : N} {xs : Tuple T} (t : T)
    (der : Derives rs n xs) : Raw (rs.map (Production.compile · t)) (.name n) xs := by
  induction der with
  | node p hm args _ ih =>
    let val := p.extend t args
    have old (i : Fin p.n) : val (p.number (.inl i)) = args i := by simp [val,Production.extend,p.decode]
    have lit (u : p.Pos) (x : T) (e : p.cell u.1 u.2=.inl x) : val (p.number (.inr u)) 0=[x] := by
      simp [val,Production.extend,p.decode,e,single]
    rw [← p.eval_correct t args val old lit]
    apply Raw.prod (p.compile t) (List.mem_map.mpr ⟨p,hm,rfl⟩) val
    intro z
    cases ph : p.ports[z.val] with
    | inl i => simpa [val,Production.compile,Production.extend,ph,Production.slot] using ih i
    | inr u =>
      let a := match p.cell u.1 u.2 with | .inl x => x | .inr _ => t
      simpa [val,Production.compile,Production.extend,ph,Production.slot,a] using
        (Raw.literal (rules := rs.map (Production.compile · t)) a)

theorem decode_derivation {rs : List (Production N T)} {s : Slot N T} {xs : Tuple T} (t : T)
    (der : Raw (rs.map (Production.compile · t)) s xs) : Meaning rs s xs := by
  induction der with
  | literal a => rfl
  | prod row hm values _ ih =>
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hm
    subst row
    let args := fun i : Fin p.n => values (p.number (.inl i))
    have kid (i : Fin p.n) : Derives rs (p.child i) (args i) := by
      have M := ih (p.number (.inl i))
      simpa only [Production.compile,p.decode,Production.slot,Meaning,args] using M
    have lit (u : p.Pos) (x : T) (e : p.cell u.1 u.2=.inl x) : values (p.number (.inr u)) 0=[x] := by
      have M := ih (p.number (.inr u))
      simp only [p.decode,Production.slot,Meaning,e] at M
      exact congrFun M 0
    change Derives rs p.head ((p.compile t).eval values)
    rw [p.eval_correct t args values (fun _ => rfl) lit]
    exact .node p hp args kid

/-- Private literal children preserve the generated language in both directions,
including productions that erase some or all components or have empty rows. -/
theorem compile_language (rs : List (Production N T)) (t : T) (start : N) (w : Word T) :
    RawLanguage (rs.map (Production.compile · t)) start w ↔ Language rs start w := by
  constructor
  · rintro ⟨xs,d,e⟩; exact ⟨xs,decode_derivation t d,e⟩
  · rintro ⟨xs,d,e⟩; exact ⟨xs,encode_derivation t d,e⟩

def HasMCFG (L : Word T→Prop) : Prop :=
  ∃ (N : Type) (symbols : List N) (rs : List (Production N T)) (start : N),
    (∀ n,n∈symbols) ∧ (∀p∈rs,p.Linear) ∧ ∀w, Language rs start w ↔ L w

theorem has_linear_of_standard {L : Word Scanner.Letter→Prop} (std : HasMCFG L) : Witness.HasLinear L := by
  obtain ⟨N,syms,rs,start,all,wf,lang⟩ := std
  let t := Scanner.Letter.t false
  refine ⟨N,syms,rs.map (Production.compile · t),start,all,?_,fun w => (compile_language rs t start w).trans (lang w)⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact p.compile_linear t (wf p hp)

/-- The standard six-letter word problem is not generated by any finite MCFG in
the usual format, with arbitrarily many output components and children. -/
theorem no_standard_mcfg : ¬ HasMCFG Scanner.WordProblem := fun h =>
  Witness.not_multiple_context_free (has_linear_of_standard h)

theorem no_standard_product {G : Type} [MullerSchupp.GroupComparisons.GroupLaw G] (g : Bool→G) (free : MullerSchupp.FreeWordProblem.FreeOn g) :
    ¬ HasMCFG (fun w => Product.evaluate g w = Product.identity) :=
  fun h => Product.no_linear_grammar g free (has_linear_of_standard h)

end Standard
end WellNestedWordProblem.ThreeTree
