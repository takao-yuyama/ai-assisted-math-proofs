import WNBoundedSlices
import WNPlaneTransport

/-! Uniformity in the number of tags: the width is chosen from the
original word problem, before the number of coordinates or their group
values are specified. -/
namespace WellNestedWordProblem.FixedWidth
open WellNestedMCFG WNPlane
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)

def AtMost (k : Nat) {T : Type} (L : Language T) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (G : Grammar T N), G.WellNested ∧ (∀ n, G.arity n≤k) ∧ G.language=L

theorem exists_width {T : Type} {L : Language T} (h : IsWellNestedMCFL L) : ∃ k, AtMost k L := by
  classical
  obtain ⟨n,G,wn,rfl⟩ := h
  exact ⟨Finset.univ.sup G.arity,Fin (n+1),inferInstance,G,wn,fun a => Finset.le_sup (Finset.mem_univ a),rfl⟩

theorem image {A B : Type} {L : Language A} (p : AtMost k L) (f : A→List B) :
    AtMost k (List.flatMap f '' L) := by
  obtain ⟨N,_inst,G,w,width,rfl⟩ := p
  exact ⟨N,_inst,imageGrammar G f,imageWN G w f,width,image_language G f⟩

theorem letters {A B : Type} [Finite B] {L : Language A} (p : AtMost k L) (f : B→A)
    (s : A→B) (right : ∀ a, f (s a)=a) : AtMost k (List.map f ⁻¹' L) := by
  obtain ⟨N,_inst,G,w,width,rfl⟩ := p
  exact ⟨N,_inst,liftGrammar G f,liftWN G w f,width,lift_language G w f s right⟩

theorem regular {A S : Type} [Finite S] {L : Language A} (p : AtMost k L) (m : List A→S)
    (cat : ∀ u u' v v', m u=m u' → m v=m v' → m (u++v)=m (u'++v')) (ac : S→Prop) :
    AtMost k {w | w∈L ∧ ac (m w)} := by
  classical
  obtain ⟨N,_inst,G,w,width,rfl⟩ := p
  let _ : Fintype N := _inst
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨_,Fintype.ofFinite (DecorName G.arity S),regularGrammar G m ac,regularWN G w m ac,?_,
    (regular_language G m cat ac).symm⟩
  rintro (_|j)
  · change 1≤k
    simpa only [G.start_arity] using width G.start
  · exact width j.1

theorem inverse {T U : Type} {L : Language T} (p : AtMost k L)
    (ts : List T) (us : List U) (ht : ∀t,t∈ts) (hu : ∀u,u∈us) (f : U→List T) (ne : ∀u,f u≠[]) :
    AtMost k ((List.flatMap f) ⁻¹' L) := by
  apply inverse_from_closures (fun {_} => AtMost k) _ _ _ p ts us ht hu f ne
  · intro A B _ L orig v s hs; exact letters orig v s hs
  · intro A S L _ orig m cat ac; exact regular orig m cat ac
  · intro A B L orig v; exact image orig v

private theorem uniform_of_letter {X T : Type} [GroupLaw X] {ev : T→X} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) (t : T) :
    ∃ k, ∀ n (val : Fin n→X), AtMost k {w | read val w=GroupLaw.one ∧ w.Pairwise (· ≤ ·)} := by
  classical
  obtain ⟨k,p⟩ := exists_width orig
  refine ⟨k,fun n val => ?_⟩
  choose spell ne ok using fun a => rep_nonempty_of_letter m t (val a)
  have pull := inverse p m.letters (List.finRange n) m.all List.mem_finRange spell ne
  have gram : AtMost k {w | read val w=GroupLaw.one} := by
    convert pull using 1
    ext w
    exact (congrArg (·=GroupLaw.one) (subst_read ok w)).symm.to_iff
  have reg := regular gram WellNestedWordProblem.BoundedSlices.summary (@WellNestedWordProblem.BoundedSlices.summary_append n) (fun s => s.2=true)
  simpa [WellNestedWordProblem.BoundedSlices.summary] using reg

theorem of_isContextFree {A : Type} [Finite A] {L : Language A} (ctx : MullerSchupp.CheckedPathLanguages.IsContextFree L) : AtMost 1 L := by
  obtain ⟨n,rs,s,lang⟩ := ctx
  refine ⟨Fin n,inferInstance,WellNestedWordProblem.Sufficiency.grammar rs s,WellNestedWordProblem.Sufficiency.grammar_well rs s,fun _ => Nat.le_refl _,?_⟩
  ext w
  constructor
  · intro d
    obtain ⟨v,h,t⟩ := WellNestedWordProblem.Sufficiency.to_tree s d
    cases h
    exact (lang w).mp t
  · exact fun hw => WellNestedWordProblem.Sufficiency.of_tree s ((lang w).mpr hw)

theorem uniform_ordered_slices {X T : Type} [GroupLaw X] {ev : T→X} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    ∃ k, ∀ n (val : Fin n→X), AtMost k {w | read val w=GroupLaw.one ∧ w.Pairwise (· ≤ ·)} := by
  classical
  by_cases live : Nonempty T
  · exact uniform_of_letter m orig live.some
  · refine ⟨1,fun n val => ?_⟩
    have full : AtMost 1 (Set.univ : Language (Fin n)) := by
      apply of_isContextFree
      let rs : MullerSchupp.FiniteCFGAssembly.Rules (Fin n) (Fin 1) := fun _ _ => True
      refine ⟨1,rs,0,fun w => ⟨fun _ => trivial,fun _ => ?_⟩⟩
      induction w with
      | nil => exact .empty trivial
      | cons a w ih => exact MullerSchupp.FiniteCFGAssembly.Tree.pair (a:=0) (b:=0) trivial (.letter trivial) (ih trivial)
    have reg := regular full WellNestedWordProblem.BoundedSlices.summary (@WellNestedWordProblem.BoundedSlices.summary_append n) (fun s => s.2=true)
    simpa [WellNestedWordProblem.BoundedSlices.summary,empty_marking m live] using reg

#print axioms uniform_ordered_slices
end WellNestedWordProblem.FixedWidth
