import WNPlaneLift
import WNPlaneRegular
import SurfaceMCFGInverse

/-! Exact inverse of a nonerasing free-monoid morphism, in the KS
well-nested grammar model, using the prefix/suffix finite automaton. -/
namespace WNPlane
open WellNestedMCFG
open WellNestedWordProblem.SurfaceMCFG.Recoding (run)
open WellNestedWordProblem.SurfaceMCFG.Inverse (Marker State machine spelled emit plain machine_run run_exact spell_out spell_plain spell_run)

theorem finite_of_list {T : Type} (xs : List T) (full : ∀x, x∈xs) : Finite T :=
  Finite.of_surjective (fun i : Fin xs.length => xs[i]) (fun x => by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (full x)
    exact ⟨⟨i,hi⟩,he⟩)

theorem inverse_from_closures (P : {A : Type} → Language A → Prop)
    (letters : ∀ {A B : Type} [Finite B] {L : Language A}, P L → ∀ (f : B → A)
      (s : A → B), (∀ a, f (s a)=a) → P (List.map f ⁻¹' L))
    (regular : ∀ {A S : Type} {L : Language A} [Finite S], P L → ∀ (m : List A → S),
      (∀ u u' v v', m u=m u' → m v=m v' → m (u++v)=m (u'++v')) →
      ∀ ac : S → Prop, P {w | w∈L ∧ ac (m w)})
    (image : ∀ {A B : Type} {L : Language A}, P L → ∀ f : A → List B, P (List.flatMap f '' L)) {T U : Type} {L : Language T} (orig : P L)
    (ts : List T) (us : List U) (ht : ∀t,t∈ts) (hu : ∀u,u∈us)
    (h : U→List T) (ne : ∀u,h u≠[]) :
    P ((List.flatMap h) ⁻¹' L) := by
  classical
  let d := machine ts us ht hu h ne
  let _ : Finite (Marker T U) := finite_of_list d.marks d.mark_full
  let _ : Finite (State us h) := finite_of_list d.states d.state_full
  have a := letters orig d.plain d.lift d.section_
  let summary (w : List (Marker T U)) := fun q : State us h => run d.step q w
  have cat (u u' v v' : List (Marker T U)) (huu : summary u=summary u') (hvv : summary v=summary v') :
      summary (u++v)=summary (u'++v') := by
    funext q; change (u++v).foldl d.step q = (u'++v').foldl d.step q
    have huq := congrFun huu q
    change u.foldl d.step q = u'.foldl d.step q at huq
    rw [List.foldl_append,List.foldl_append,huq]
    exact congrFun hvv _
  let accept (v : State us h → State us h) := d.accept (v d.initial)
  have b := regular a summary cat accept
  have c := image b (fun m => (d.output m).toList)
  convert c using 1
  ext w; constructor
  · intro hw
    let ms := w.flatMap (spelled h)
    refine ⟨ms,⟨?_,?_⟩,spell_out h w⟩
    · change ms.map (plain h ne) ∈ L
      simpa [ms,spell_plain] using hw
    · change (run d.step d.initial ms).val=some []
      rw [machine_run]; exact spell_run h w
  · rintro ⟨ms,⟨hw,ok⟩,eq⟩
    change (run d.step d.initial ms).val=some [] at ok
    rw [machine_run] at ok
    change emit ms=w at eq
    have he := run_exact h ne ms [] [] ok
    simp only [List.nil_append,List.append_nil,eq] at he
    change w.flatMap h ∈ L
    rw [he]
    exact hw

theorem inverse_nonempty {T U : Type} {L : Language T} (orig : IsWellNestedMCFL L)
    (ts : List T) (us : List U) (ht : ∀t,t∈ts) (hu : ∀u,u∈us)
    (h : U→List T) (ne : ∀u,h u≠[]) :
    IsWellNestedMCFL ((List.flatMap h) ⁻¹' L) := by
  apply inverse_from_closures (fun {_} => IsWellNestedMCFL) _ _ _ orig ts us ht hu h ne
  · intro A B _ L p f s hs; exact inverse_letters p f s hs
  · intro A S L _ p m cat ac; exact regular_closed p m cat ac
  · intro A B L p f; exact image_closed p f

#print axioms inverse_nonempty
end WNPlane
