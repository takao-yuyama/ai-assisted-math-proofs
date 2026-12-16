import WNPlaneSyllableRule
import WNPlaneSyllableCompression

/-! A binary parse rule carries an original nonterminal, a suffix of an
original rule body, or a literal block. All dependence on the number of
syllables lies in the attached finite tuple of interval endpoints. -/
namespace WNPlane.SyllableParser
open WellNestedMCFG TreeAdjoiningLanguages.HeadFiniteFibers
open SyllableSpans SyllableTrace SyllableRule SyllableTree
variable {A B N : Type}
variable (G : Grammar A N)

noncomputable def suffixes := [] :: G.rules_finite.toFinset.toList.flatMap (fun p => p.body.tails)
def Suffix := {ns : List N // ns∈suffixes G}
private theorem suffix_iff (xs : List N) : xs∈suffixes G ↔ xs=[] ∨ ∃p∈G.rules,xs<:+p.body := by
  classical
  simp [suffixes,List.mem_tails]
theorem body_suffix {p : Rule A N} (hp : p∈G.rules) : p.body∈suffixes G :=
  (suffix_iff _ _).mpr (.inr ⟨p,hp,List.suffix_refl _⟩)
theorem tail_suffix {a : N} {s : List N} (h : a::s∈suffixes G) : s∈suffixes G := by
  obtain e|⟨p,hp,sub⟩ := (suffix_iff _ _).mp h
  · contradiction
  · exact (suffix_iff _ _).mpr (.inr ⟨p,hp,(List.suffix_cons a s).trans sub⟩)
theorem empty_suffix : []∈suffixes G := List.mem_cons_self

abbrev Kind := N⊕Option (Suffix G)
abbrev Label := Ann (Kind G)

instance [Finite N] : Finite (Kind G) := by
  let _ : Finite (Suffix G) := (suffixes G).finite_toSet.to_subtype
  exact inferInstanceAs (Finite (N⊕Option (Suffix G)))

noncomputable def literalCap : ℕ := G.rules_finite.toFinset.sup (fun p => (terminals p.terms).length)
theorem literal_le {p : Rule A N} (h : p∈G.rules) : (terminals p.terms).length≤literalCap G :=
  Finset.le_sup (f:=fun q : Rule A N => (terminals q.terms).length) (G.rules_finite.mem_toFinset.mpr h)

noncomputable def rank : Kind G→ℕ
  | .inl a => G.arity a
  | .inr none => literalCap G
  | .inr (some s) => (s.val.map G.arity).sum

noncomputable def bound [Finite N] : ℕ := by
  classical
  let _ : Fintype (Kind G) := Fintype.ofFinite _
  exact Finset.univ.sup (rank G)+1
theorem arity_le [Finite N] (a : Kind G) : rank G a+1≤bound G := by
  classical
  let _ : Fintype (Kind G) := Fintype.ofFinite _
  exact Nat.add_le_add_right (Finset.le_sup (f:=rank G) (Finset.mem_univ a)) _

def name (a : N) (vs : List Trace) : Label G := (.inl a,pack vs)
def cost (vs : List Trace) : Label G := (.inr none,pack vs)
def seq (s : Suffix G) (vs : List Trace) : Label G := (.inr (some s),pack vs)

def good (ls : List Trace) := ∀s∈ls,SyllableTrace.Valid s
def readOK (rs : List (List Trace)) := ∀r∈rs,summarize r≠.bad

inductive Leaf : Label G→Prop
  | literals (vs : List Trace) (limit : vs.length≤literalCap G) : Leaf (cost G vs)
  | empty : Leaf (seq G ⟨[],empty_suffix G⟩ [])

inductive Fork (f : B→A) (edge : B→Trace) : Label G→Label G→Label G→Prop
  | rule (p : Rule B N) (belongs : onRule f p∈G.rules) (args : List (List Trace))
      (sizes : args.map List.length=p.body.map G.arity)
      (linear : (vars p.terms).Perm (bodyVariables G.arity p.body))
      (ok : readOK (rows edge args p.terms))
      (valid : ∀r∈rows edge args p.terms,good r) :
      Fork f edge (name G p.head ((rows edge args p.terms).map summarize))
        (cost G ((terminals p.terms).map edge)) (seq G ⟨p.body,body_suffix G belongs⟩ args.flatten)
  | cons (a : N) (ns : List N) (suffix : a::ns∈suffixes G) (s t : List Trace)
      (arity : s.length=G.arity a) (ranks : t.length=(ns.map G.arity).sum) (valid : good (s++t)) :
      Fork f edge (seq G ⟨a::ns,suffix⟩ (s++t)) (name G a s) (seq G ⟨ns,tail_suffix G suffix⟩ t)

def grammar (f : B→A) (edge : B→Trace) : Rules (Label G) where
  leaf n a b := Leaf G n ∧ a=0 ∧ b=0
  fork := Fork G f edge
  small := by rintro _ _ _ ⟨_,_,rfl⟩; decide

private theorem nt_width {a : N} {vs : List Trace} (e : vs.length=G.arity a) [Finite N] :
    (name G a vs).2.length≤bound G := by simpa [name,pack,e,rank] using arity_le G (.inl a)
private theorem seq_width {s : Suffix G} {vs : List Trace} (e : vs.length=(s.val.map G.arity).sum) [Finite N] :
    (seq G s vs).2.length≤bound G := by simpa [seq,pack,e,rank] using arity_le G (.inr (some s))

private theorem flat_length (rows : List (List Trace)) : rows.flatten.length=(rows.map List.length).sum := by
  induction rows with | nil => rfl | cons a r ih => simp [ih]

theorem local_fork [Finite N] {f : B→A} {edge : B→Trace} {a l r : Label G} (fork : Fork G f edge a l r) :
    a.2.length≤bound G ∧ amount weight l.2+amount weight r.2≤amount weight a.2 ∧
    (amount weight l.2=amount weight a.2→Nonempty (Child a.2 l.2)) ∧
    (amount weight r.2=amount weight a.2→Nonempty (Child a.2 r.2)) := by
  cases fork with
  | rule p hp args sizes linear ok valid =>
    have bounds := binary_layout (rows edge args p.terms) _ _ (symbol_perm p args linear sizes) valid ok
    have dim : p.terms.length=G.arity p.head := by simpa only [onRule,onTerms,List.length_map] using (G.valid _ hp).1
    exact ⟨nt_width G (by simpa [rows] using dim),bounds.1.le,bounds.2⟩
  | cons i ns tail x y arity ranks valid =>
    let rs := (x++y).map (fun s => [s])
    have collapse : rs.map summarize=x++y := by simp [rs,Function.comp_def,join_empty]
    have gd : ∀r∈rs,good r := by
      intro row hr; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact fun t h => (List.mem_singleton.mp h) ▸ valid _ hs
    have ok : readOK rs := by
      intro row hr; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      have h := valid _ hs
      rcases s <;> simp_all [SyllableTrace.Valid]
    have concat (ss : List Trace) : (ss.map (fun s => [s])).flatten=ss := by induction ss with | nil => rfl | cons a t ih => simp [ih]
    have data := binary_layout rs x y (by rw [show rs.flatten=x++y from concat _]) gd ok
    rw [collapse] at data
    have dim : (x++y).length=((i::ns).map G.arity).sum := by simp [arity,ranks]
    exact ⟨seq_width G dim,data.1.le,data.2⟩

theorem local_tree [Finite N] {f : B→A} {edge : B→Trace} (t : TreeAdjoiningLanguages.HeadFiniteFibers.Tree (Label G))
    (ok : TreeAdjoiningLanguages.HeadFiniteFibers.Valid (grammar G f edge) t) : Local (bound G) t := by
  induction t with
  | leaf n a b =>
    obtain ⟨h,_,_⟩ := ok
    cases h with
    | literals vs len =>
      have cap := arity_le G (.inr none)
      change literalCap G+1≤_ at cap
      change (pack vs).length≤_
      simpa only [pack,List.length_cons,List.length_map] using (Nat.add_le_add_right len 1).trans cap
    | empty => exact seq_width G rfl
  | fork a l r il ir =>
    obtain ⟨arity,mass,left,right⟩ := local_fork G ok.1
    exact ⟨arity,mass,left,right,il ok.2.1,ir ok.2.2⟩

#print axioms local_tree
end WNPlane.SyllableParser
