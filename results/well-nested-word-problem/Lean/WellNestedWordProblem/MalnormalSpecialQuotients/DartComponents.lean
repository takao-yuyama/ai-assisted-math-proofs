import WellNestedWordProblem.MalnormalSpecialQuotients.BinaryFaceComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartComponents

/-! Contracting the monochromatic components of an ordered
two-colour face complex preserves its components. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {C : Type} [Preorder C] (red : C → Prop)

theorem classify_surjective : Function.Surjective (classify red) := by
  rintro (c|c)
  · induction c using Quot.ind with
    | _ u => exact ⟨u.val,black_kind red u.property⟩
  · induction c using Quot.ind with
    | _ u => exact ⟨u.val,red_kind red u.property⟩

private abbrev joins := Relation.EqvGen (fun x y : C => x ≤ y)

private theorem same_kind_connected {x y : C} (h : classify red x = classify red y) : joins x y := by
  let P := fiber (classify red) (classify red y)
  let a : {u // P u} := ⟨x,h⟩
  let b : {u // P u} := ⟨y,rfl⟩
  obtain ⟨p⟩ := component_connected red _ a b
  let F := ChamberGluing.fromPart P
  exact Quot.eqvGen_exact (component_of_arrow (F.map p))

private theorem adjacent_kind_connected {x y : C} (h : (graph (classify red)).Adj (classify red x) (classify red y)) :
    joins x y := by
  let j := classify red x
  let k := classify red y
  have lift (caseJ : j = classify red x) (caseK : k = classify red y)
      (ed : (graph (classify red)).Adj j k) : joins x y := by
    generalize j = u at caseJ ed
    generalize k = v at caseK ed
    rcases u with a|b <;> rcases v with c|d
    · exact False.elim ed
    · obtain ⟨f⟩ := ed
      have left : classify red x = classify red f.val.1.val := caseJ.symm.trans f.val.1.property.symm
      have right : classify red f.val.2.val = classify red y := f.val.2.property.trans caseK
      exact .trans _ _ _ (same_kind_connected red left)
        (.trans _ _ _ (.rel _ _ f.property) (same_kind_connected red right))
    · obtain ⟨f⟩ := ed
      have left : classify red x = classify red f.val.2.val := caseJ.symm.trans f.val.2.property.symm
      have right : classify red f.val.1.val = classify red y := f.val.1.property.trans caseK
      exact .trans _ _ _ (same_kind_connected red left)
        (.trans _ _ _ (.symm _ _ (.rel _ _ f.property)) (same_kind_connected red right))
    · exact False.elim ed
  exact lift rfl rfl h

/-- Two actual cells belong to the same component exactly when
their colour components are linked by the dart graph. -/
theorem dart_graph_reachable_iff
    (up : ∀ {x y}, x ≤ y → red x → red y) (x y : C) :
    (graph (classify red)).Reachable (classify red x) (classify red y) ↔ joins x y := by
  constructor
  · rintro ⟨walk⟩
    have travelled {j k} (p : (graph (classify red)).Walk j k) :
        ∀ u v, classify red u = j → classify red v = k → joins u v := by
      induction p with
      | nil => exact fun _ _ hu hv => same_kind_connected red (hu.trans hv.symm)
      | @cons l m n edge tail ih =>
        intro u v hu hv
        obtain ⟨z,hz⟩ := classify_surjective red m
        have taken : (graph (classify red)).Adj (classify red u) (classify red z) := by
          rw [hu,hz]
          exact edge
        exact .trans _ _ _ (adjacent_kind_connected red taken) (ih z v hz hv)
    exact travelled walk x y rfl rfl
  · intro path
    induction path with
    | rel a b h =>
      rcases kind_up red up h with same|⟨l,r,left,right⟩
      · exact same ▸ .refl _
      · have edge : (graph (classify red)).Adj (.inl l) (.inr r) :=
          ⟨⟨(⟨a,left⟩,⟨b,right⟩),h⟩⟩
        rw [left,right]
        exact edge.reachable
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

end
end WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest.dart_graph_reachable_iff
