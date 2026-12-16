import WNParikhTrees
import KanazawaSalvati.Contribution
import Mathlib.Data.List.Infix
import Mathlib.Basic.Finite.Sum

/-! The commutative weight of a word in a nondeleting MCFG is exactly the
sum of terminal contributions of the nodes in a finite binary grammar.
The binary auxiliary names are suffixes of actual rule bodies. -/
namespace WellNestedWordProblem.ParikhGrammar
open WellNestedMCFG
open TreeAdjoiningLanguages.HeadFiniteFibers (Tree Rules Valid tag)
open WellNestedWordProblem.ParikhTrees (treeWeight)

variable {T N M : Type} [AddCommMonoid M]

private noncomputable def suffixes (G : Grammar T N) : List (List N) :=
  [] :: G.rules_finite.toFinset.toList.flatMap (fun r => r.body.tails)

private theorem suffix_mem (G : Grammar T N) (xs : List N) :
    xs ∈ suffixes G ↔ xs = [] ∨ ∃ p ∈ G.rules, xs <:+ p.body := by
  classical
  simp [suffixes,List.mem_tails]

private theorem body_mem (G : Grammar T N) (p : G.rules) : p.val.body ∈ suffixes G :=
  (suffix_mem G _).mpr (.inr ⟨p,p.property,List.suffix_refl _⟩)

private theorem tail_mem (G : Grammar T N) {a : N} {as : List N} (h : a::as ∈ suffixes G) :
    as ∈ suffixes G := by
  obtain h | ⟨p,hp,sub⟩ := (suffix_mem G _).mp h
  · contradiction
  · exact (suffix_mem G _).mpr (.inr ⟨p,hp,(List.suffix_cons a as).trans sub⟩)

private abbrev Suffix (G : Grammar T N) := {as : List N // as ∈ suffixes G}
private abbrev Label (G : Grammar T N) := N ⊕ G.rules ⊕ Suffix G

private abbrev name (G : Grammar T N) (a : N) : Label G := .inl a
private abbrev cost (G : Grammar T N) (p : G.rules) : Label G := .inr (.inl p)
private abbrev seqName (G : Grammar T N) (s : List N) (hs : s ∈ suffixes G) : Label G :=
  .inr (.inr ⟨s,hs⟩)

private inductive Leaf (G : Grammar T N) : Label G → Prop
  | cost (p : G.rules) : Leaf G (WellNestedWordProblem.ParikhGrammar.cost G p)
  | empty : Leaf G (seqName G [] ((suffix_mem G []).mpr (.inl rfl)))

private inductive Fork (G : Grammar T N) : Label G → Label G → Label G → Prop
  | rule (p : G.rules) : Fork G (name G p.val.head) (cost G p) (seqName G p.val.body (body_mem G p))
  | cons (a : N) (as : List N) (hs : a::as ∈ suffixes G) :
      Fork G (seqName G (a::as) hs) (name G a) (seqName G as (tail_mem G hs))

private def binary (G : Grammar T N) : Rules (Label G) where
  leaf n a b := Leaf G n ∧ a = 0 ∧ b = 0
  fork := Fork G
  small := by rintro _ _ _ ⟨_,_,rfl⟩; decide

private def labelWeight (G : Grammar T N) (f : T → M) : Label G → M
  | .inr (.inl p) => MCFG.value f (terminals p.val.terms)
  | _ => 0

private def Generates (G : Grammar T N) (f : T → M) (q : Label G) (x : M) :=
  ∃ t, Valid (binary G) t ∧ tag t = q ∧ treeWeight (labelWeight G f) t = x

private theorem one_leaf (G : Grammar T N) (f : T → M) {q : Label G} (h : Leaf G q) :
    Generates G f q (labelWeight G f q) :=
  ⟨.leaf q 0 0,⟨h,rfl,rfl⟩,rfl,by simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,WellNestedWordProblem.ParikhTrees.labels]⟩

private theorem one_fork (G : Grammar T N) (f : T → M) {q l r : Label G} (h : Fork G q l r)
    {u v : M} (wu : Generates G f l u) (wv : Generates G f r v) :
    Generates G f q (labelWeight G f q + (u + v)) := by
  obtain ⟨a,va,ta,rfl⟩ := wu
  obtain ⟨b,vb,tb,rfl⟩ := wv
  exact ⟨.fork q a b,⟨by change Fork G q (tag a) (tag b); rw [ta,tb]; exact h,va,vb⟩,rfl,
    by simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,WellNestedWordProblem.ParikhTrees.labels]⟩

private theorem forward (G : Grammar T N) (nondelete : ∀ p ∈ G.rules,
    (vars p.terms).Perm (bodyVariables G.arity p.body)) (f : T → M)
    {a : N} {ws : Tuple T} (d : G.Derives a ws) :
    Generates G f (name G a) (MCFG.value f ws.flatten) := by
  refine Grammar.Derives.rec
    (motive_1 := fun a ws _ => Generates G f (name G a) (MCFG.value f ws.flatten))
    (motive_2 := fun as args _ => ∀ hs : as ∈ suffixes G,
      Generates G f (seqName G as hs) (MCFG.value f args.flatten.flatten)) ?_ ?_ ?_ d
  · intro p hp args hargs ih
    let r : G.rules := ⟨p,hp⟩
    have h := one_fork G f (Fork.rule r) (one_leaf G f (Leaf.cost r)) (ih (body_mem G r))
    rw [MCFG.terminal_contribution_formula f G.arity p args (nondelete p hp) (hargs.imp (fun _ _ v => v.arity))]
    simpa [labelWeight,r] using h
  · intro hs
    simpa [labelWeight] using one_leaf G f Leaf.empty
  · intro a ws as args _ _ ih ihs hs
    simpa [labelWeight] using one_fork G f (Fork.cons a as hs) ih (ihs (tail_mem G hs))

private def Meaning (G : Grammar T N) (f : T → M) : Label G → M → Prop
  | .inl a,x => ∃ ws, G.Derives a ws ∧ MCFG.value f ws.flatten = x
  | .inr (.inl p),x => x = MCFG.value f (terminals p.val.terms)
  | .inr (.inr s),x => ∃ args, List.Forall₂ G.Derives s.val args ∧ MCFG.value f args.flatten.flatten = x

private theorem backward (G : Grammar T N) (nondelete : ∀ p ∈ G.rules,
    (vars p.terms).Perm (bodyVariables G.arity p.body)) (f : T → M)
    (t : Tree (Label G)) (v : Valid (binary G) t) :
    Meaning G f (tag t) (treeWeight (labelWeight G f) t) := by
  induction t with
  | leaf q a b =>
    have h : Leaf G q := v.1
    cases h with
    | cost p => simp [tag,treeWeight,WellNestedWordProblem.ParikhTrees.total,WellNestedWordProblem.ParikhTrees.labels,Meaning,labelWeight]
    | empty => exact ⟨[],.nil,by simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,WellNestedWordProblem.ParikhTrees.labels,labelWeight]⟩
  | fork q lt rt ih jh =>
    have left := ih v.2.1
    have right := jh v.2.2
    generalize le : tag lt = l at left
    generalize re : tag rt = r at right
    have h : Fork G q l r := by rw [←le,←re]; exact v.1
    have wt : treeWeight (labelWeight G f) (.fork q lt rt) =
        labelWeight G f q + (treeWeight (labelWeight G f) lt + treeWeight (labelWeight G f) rt) := by
      simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,WellNestedWordProblem.ParikhTrees.labels]
    rw [wt]; change Meaning G f q _
    cases h with
    | rule p =>
      obtain ⟨args,der,wgt⟩ := right
      refine ⟨_,Grammar.Derives.step p.val p.property args der,?_⟩
      rw [MCFG.terminal_contribution_formula f G.arity _ args (nondelete _ p.property)
        (der.imp (fun _ _ v => v.arity)),wgt]
      simpa [labelWeight] using congrArg (· + treeWeight (labelWeight G f) rt) left.symm
    | cons a as hs =>
      obtain ⟨ws,der,wtl⟩ := left
      obtain ⟨args,ders,wtr⟩ := right
      exact ⟨ws::args,.cons der ders,by simp [labelWeight,wtl,wtr]⟩

/-- The theorem uses only nondeletion. Component order and crossing conditions
are irrelevant for the commutative image. -/
theorem semilinear_of_nondeleting [Finite N] (G : Grammar T N)
    (nondelete : ∀ p ∈ G.rules, (vars p.terms).Perm (bodyVariables G.arity p.body))
    (weight : T → M) : IsSemilinearSet ((MCFG.value weight) '' G.language) := by
  classical
  let : Finite G.rules := G.rules_finite.to_subtype
  let : Finite (Suffix G) := (suffixes G).finite_toSet.to_subtype
  let : Fintype (Label G) := Fintype.ofFinite _
  have eq : (MCFG.value weight) '' G.language = {x | Generates G weight (name G G.start) x} := by
    ext x
    constructor
    · rintro ⟨w,d,rfl⟩
      simpa using forward G nondelete weight d
    · rintro ⟨t,vt,rt,rfl⟩
      have h := backward G nondelete weight t vt
      rw [rt] at h
      obtain ⟨ws,der,sz⟩ := h
      have len := der.arity.trans G.start_arity
      obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp len
      exact ⟨w,der,by simpa using sz⟩
  rw [eq]
  exact WellNestedWordProblem.ParikhTrees.spectrum_semilinear (binary G) (labelWeight G weight) (name G G.start)

theorem semilinear_of_wellNested {L : Language T} (h : IsWellNestedMCFL L) (weight : T → M) :
    IsSemilinearSet ((MCFG.value weight) '' L) := by
  obtain ⟨n,G,wn,rfl⟩ := h
  exact semilinear_of_nondeleting G (fun p hp => (wn p hp).1) weight

#print axioms semilinear_of_wellNested

end WellNestedWordProblem.ParikhGrammar
