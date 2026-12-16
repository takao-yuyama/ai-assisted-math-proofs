import WNPlaneObstruction
import WNSufficiency

/-! Changes of alphabet, subgroup embeddings, and quotient maps with
finitely generated kernel for an arbitrary (possibly empty) finite marking. -/
namespace WNPlane
open WellNestedMCFG
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.FiniteCFGAssembly (Rules Tree)

variable {G H T U K : Type} [GroupLaw G] [GroupLaw H]

theorem univ_wn (u : List U) (hu : ∀a,a∈u) : IsWellNestedMCFL (Set.univ : Language U) := by
  let _ : Finite U := finite_of_list u hu
  apply WellNestedWordProblem.Sufficiency.of_isContextFree
  let rs : Rules U (Fin 1) := fun _ _ => True
  refine ⟨1,rs,0,fun w => ⟨fun _ => True.intro,fun _ => ?_⟩⟩
  induction w with
  | nil => exact .empty trivial
  | cons a w ih =>
    exact Tree.pair (a := (0 : Fin 1)) (b := (0 : Fin 1)) trivial (.letter trivial) (ih trivial)

/-- All ambient elements collapse if the generating alphabet has no letter. -/
theorem empty_marking {ev : T→G} (m : Marking ev) (none_ : ¬ Nonempty T) (g : G) :
    g = GroupLaw.one := by
  obtain ⟨w,rfl⟩ := m.generates g
  cases w with
  | nil => rfl
  | cons t w => exact False.elim (none_ ⟨t⟩)

/-- Pull back the word problem to any finite alphabet labelled by group
elements. Its letters may have value one. -/
theorem word_problem_pull {ev : T→G} (m : Marking ev) (u : List U) (hu : ∀a,a∈u)
    (val : U → G) (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    IsWellNestedMCFL {w | read val w=GroupLaw.one} := by
  by_cases live : Nonempty T
  · obtain ⟨t⟩ := live
    exact pull_word_problem m u hu (fun a => rep_nonempty_of_letter m t (val a)) orig
  · have all : {w | read val w = GroupLaw.one} = Set.univ :=
      Set.eq_univ_of_forall (fun w => empty_marking m live _)
    exact all ▸ univ_wn u hu

theorem subgroup_word_problem {ev : T→G} (m : Marking ev)
    {val : U → H} (u : List U) (hu : ∀a,a∈u)
    (i : H → G) (inj : Function.Injective i) (one : i GroupLaw.one = GroupLaw.one)
    (mul : ∀a b, i (GroupLaw.mul a b) = GroupLaw.mul (i a) (i b))
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    IsWellNestedMCFL {w | read val w=GroupLaw.one} := by
  by_cases live : Nonempty T
  · obtain ⟨t⟩ := live
    exact subgroup_word_problem_of_letter m t u hu i inj one mul orig
  · have all : {w | read val w = GroupLaw.one} = Set.univ :=
      Set.eq_univ_of_forall (fun w => inj ((empty_marking m live _).trans one.symm))
    exact all ▸ univ_wn u hu

theorem same_marking {ev : T→G} (m : Marking ev) {val : U → G} (v : Marking val) :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ IsWellNestedMCFL {w | read val w=GroupLaw.one} :=
  ⟨word_problem_pull m v.letters v.all val, word_problem_pull v m.letters m.all ev⟩

private def dropAux : U ⊕ K → List U
  | .inl x => [x]
  | .inr _ => []

private theorem map_read {X Y D : Type} [GroupLaw D] (f : X→Y) (v : Y→D) (w : List X) :
    read v (w.map f)=read (v ∘ f) w := by
  induction w with | nil => rfl | cons t w ih => exact congrArg (GroupLaw.mul _) ih

private theorem hom_read (i : G→H) (one : i GroupLaw.one = GroupLaw.one)
    (mul : ∀ a b, i (GroupLaw.mul a b)=GroupLaw.mul (i a) (i b))
    (v : U→G) (w : List U) : i (read v w)=read (i ∘ v) w := by
  induction w with
  | nil => exact one
  | cons a w ih => change i (GroupLaw.mul _ _) = _; rw [mul,ih]; rfl

/-- A quotient projection onto H; the finitely many kernel letters generate
the kernel as a monoid (signed subgroup generators provide such letters). -/
theorem quotient_word_problem {ev : T→G} (m : Marking ev)
    (π : G→H) (sur : Function.Surjective π) (one : π GroupLaw.one=GroupLaw.one)
    (mul : ∀ a b, π (GroupLaw.mul a b) = GroupLaw.mul (π a) (π b))
    (ks : List K) (hk : ∀k,k∈ks) (ker : K→G)
    (ker_trivial : ∀ k, π (ker k)=GroupLaw.one)
    (ker_full : ∀ x, π x=GroupLaw.one → ∃ w, read ker w=x)
    (v : U→H) (us : List U) (hu : ∀u,u∈us)
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    IsWellNestedMCFL {w | read v w=GroupLaw.one} := by
  classical
  choose lift hl using fun u => sur (v u)
  let g : U ⊕ K → G := Sum.elim lift ker
  let symbols : List (U ⊕ K) := us.map .inl ++ ks.map .inr
  have full (a : U ⊕ K) : a ∈ symbols := by cases a <;> simp [symbols,hu,hk]
  have h := image_closed (word_problem_pull m symbols full g orig) (dropAux (U := U) (K := K))
  have project (z : List (U⊕K)) : read v (z.flatMap dropAux) = π (read g z) := by
    induction z with
    | nil => exact one.symm
    | cons a z ih =>
      cases a with
      | inl a => change GroupLaw.mul (v a) (read v (z.flatMap dropAux)) = π (GroupLaw.mul (lift a) (read g z)); rw [mul,hl,ih]
      | inr k => change read v (z.flatMap dropAux)=π (GroupLaw.mul (ker k) (read g z)); rw [mul,ker_trivial,GroupLaw.one_mul,ih]
  convert h using 1
  ext w
  constructor
  · intro ok
    let x := read lift w
    have hx : π x=GroupLaw.one := by
      rw [show π x=read (π ∘ lift) w from hom_read π one mul lift w]
      rw [show π ∘ lift = v from funext hl]; exact ok
    have hi : π (GroupLaw.inv x)=GroupLaw.one := by
      have hh := (mul (GroupLaw.inv x) x).symm
      rwa [GroupLaw.inv_mul,one,hx,GroupLaw.mul_one] at hh
    obtain ⟨t,ht⟩ := ker_full _ hi
    refine ⟨w.map .inl ++ t.map .inr,?_,?_⟩
    · change read g _ = GroupLaw.one
      have left : read g (w.map .inl) = x := by
        exact map_read Sum.inl g w
      have right : read g (t.map .inr) = read ker t := by
        exact map_read Sum.inr g t
      rw [MullerSchupp.GrammarDifferences.read_append,left,right,ht,GroupLaw.mul_inv]
    · simp [dropAux,List.flatMap_map]
  · rintro ⟨z, hz,rfl⟩
    change read g z=GroupLaw.one at hz
    change read v (z.flatMap dropAux) = GroupLaw.one
    rw [project,hz,one]

#print axioms subgroup_word_problem
#print axioms quotient_word_problem
end WNPlane
