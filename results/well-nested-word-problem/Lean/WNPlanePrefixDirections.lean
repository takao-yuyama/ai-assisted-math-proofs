import WNPlaneDistinctDirections

/-! Simultaneous eventual separation of all prefix-conjugated directions in
a fixed short or minimal word. The threshold is shared by every pair of
positions in the finite word. -/
namespace WNPlane.ShortCoset
open WellNestedMCFG WellNestedWordProblem.PowerRays
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (pow conj Related InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

def positions (w : List G) : List (List G × G) := go w where
  go
  | [] => []
  | z::l => ([],z)::(go l).map (fun p => (z::p.1,p.2))

omit [Group G] in
theorem split_position {p : List G} {x : G} {w : List G} (mem : (p,x)∈positions w) :
    ∃v,w=p++x::v := by
  induction w generalizing p x with
  | nil => simp [positions,positions.go] at mem
  | cons a w ih =>
    change (p,x)∈([],a)::(positions w).map (fun z => (a::z.1,z.2)) at mem
    rcases List.mem_cons.mp mem with e|h
    · cases e; exact ⟨w,rfl⟩
    · obtain ⟨⟨q,b⟩,hq,e⟩ := List.mem_map.mp h
      cases e
      obtain ⟨v,hv⟩ := ih hq
      exact ⟨v,congrArg (List.cons a) hv⟩

def prefixDirections (w : List G) (n : ℕ) : List G := (positions w).map (fun p => conj (pure p.1 n) p.2)

theorem directions_cons (z : G) (w : List G) (n : ℕ) :
    prefixDirections (z::w) n=z::(prefixDirections w n).map (conj (pow z n)) := by
  change conj (pure [] n) z :: _ = _
  rw [show conj (pure [] n) z=z from MullerSchupp.ParentCosets.one_conj z]
  congr 1
  change ((positions w).map (fun p => (z::p.1,p.2))).map _ = ((positions w).map _).map _
  simp only [List.map_map]
  apply List.map_congr_left
  intro p _
  exact MullerSchupp.ParentCosets.conj_comp (pow z n) (pure p.1 n) p.2

private theorem cancel_conj (g : G) {x y : G} (rel : Related (conj g x) (conj g y)) : Related x y := by
  have back := MullerSchupp.ParentCosets.related_conj g⁻¹ rel
  simpa only [←MullerSchupp.ParentCosets.conj_comp,show MullerSchupp.GroupComparisons.GroupLaw.mul g⁻¹ g=1 from inv_mul_cancel g,
    show ∀u:G,conj 1 u=u from MullerSchupp.ParentCosets.one_conj] using back

private theorem powfix (x : G) (n : ℕ) : conj (pow x n) x=x := by
  rw [natPow_project]
  change x^n*x*(x^n)⁻¹=x
  rw [((Commute.refl x).pow_left n).eq,mul_inv_cancel_right]

private theorem separated_prefix (v w : List G) (s : separated (v++w)) : separated v := by
  induction v with
  | nil => trivial
  | cons a v ih =>
    cases v with
    | nil => trivial
    | cons b v => exact ⟨s.1,ih s.2⟩

private theorem separated_tail {z : G} {w : List G} (s : separated (z::w)) : separated w := by
  cases w with | nil => trivial | cons a l => exact s.2

theorem prefix_separation {ev:T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤)
    (local_ : MullerSchupp.ParentCosets.LocalLines G) {M : ℕ} (no : NoShortIdentity G M)
    (w : List G) (length : w.length≤M)
    (growth : ∀z∈w,RelativePolynomial S (commensuratorSubgroup z))
    (s : separated w) (live : ∀g∈w,InfiniteOrder g) :
    ∃ B : ℕ,∀n>B, (prefixDirections w n).Pairwise (fun a b => ¬Related a b) := by
  classical
  induction w with
  | nil => exact ⟨0,by simp [prefixDirections,positions,positions.go]⟩
  | cons z w ih =>
    have gt (g : G) (hg : g∈w) := growth g (List.mem_cons_of_mem _ hg)
    have liveTail (g : G) (hg : g∈w) := live g (List.mem_cons_of_mem _ hg)
    obtain ⟨B₀,tail⟩ := ih (by simp at length; omega) gt (separated_tail s) liveTail
    let I := {p : List G × G // p∈positions w}
    have one (q : I) : ∃B:ℕ,∀n>B,¬Related z (conj (pure q.val.1 n) q.val.2) := by
      obtain ⟨⟨p,b⟩,mem⟩ := q
      obtain ⟨v,eq⟩ := split_position mem
      change ∃ B : ℕ, ∀n>B,¬Related z (conj (pure p n) b)
      cases p with
      | nil =>
        have sep : ¬Related z b := by subst w; exact s.1
        exact ⟨0,fun n _ => by simpa only [show conj (pure ([]:List G) n) b=b from MullerSchupp.ParentCosets.one_conj b] using sep⟩
      | cons a p =>
        have apart : separated (z::a::p) := by
          apply separated_prefix _ (b::v)
          simpa only [eq,List.cons_append] using s
        have sz : (a::p).length+1<M := by simp [eq] at length; simp; omega
        exact separated_transport m wp fin gen z b a p (growth z (by simp)) local_ (live z (by simp))
          no sz (separated_tail apart) (fun g hg => liveTail g (by rw [eq]; exact List.mem_append_left _ hg)) apart.1
    choose bound good using one
    let B₁ := (positions w).attach.toFinset.sup bound
    refine ⟨max B₀ B₁,fun n hn => ?_⟩
    rw [directions_cons,List.pairwise_cons,List.pairwise_map]
    refine ⟨?_,(tail n (lt_of_le_of_lt (Nat.le_max_left _ _) hn)).imp (fun {a b} apart rel => apart (cancel_conj _ rel))⟩
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    let q : I := ⟨p,hp⟩
    have le : bound q≤B₁ := Finset.le_sup (f:=bound) (List.mem_toFinset.mpr (List.mem_attach _ q))
    intro eq
    apply good q n (lt_of_le_of_lt (le.trans (Nat.le_max_right _ _)) hn)
    exact cancel_conj (pow z n) (by simpa only [powfix] using eq)

#print axioms prefix_separation
end WNPlane.ShortCoset
