import WNSurfaceGraphCoverOccurrences
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
variable {Q X J:Type} [Group Q] (π:FreeGroup X→*Q) (t:Tree π)

def forget (a:Lit (Name π t)) : Lit (Edge Q X) := (a.1.val,a.2)
theorem original (a b:Lit (Name π t)) (h:forget π t a=forget π t b) : a=b :=
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun c:Lit (Edge Q X)=>c.2) h)

theorem kept (w:Word (Edge Q X)) (a:Lit (Name π t)) : a∈collapse π t w ↔ forget π t a∈w := by
  classical
  induction w with
  | nil => simp [collapse]
  | cons b w ih =>
    change a∈outside π t b++collapse π t w ↔ _
    rw [List.mem_append,ih,List.mem_cons]
    apply or_congr_left
    by_cases h:inTree t b.1
    · simp only [outside,dite_eq_left h,List.not_mem_nil,false_iff]
      intro eq; have key : a.1.val=b.1 := congrArg Prod.fst eq
      exact a.1.property (key.symm ▸ h)
    · simp only [outside,dite_eq_right h,List.mem_singleton]
      constructor
      · rintro rfl; rfl
      · intro eq; exact original π t _ _ eq

theorem projected (w:Word (Edge Q X)) :
    ((collapse π t w).map (forget π t)).Sublist w := by
  classical
  induction w with
  | nil => exact .slnil
  | cons a w ih =>
    change ((outside π t a++collapse π t w).map _).Sublist _
    by_cases h:inTree t a.1
    · simpa [outside,h] using ih.cons a
    · simpa [outside,h,forget] using ih.cons_cons a

theorem collapsed_nodup (w:Word (Edge Q X)) (h:w.Nodup) : (collapse π t w).Nodup :=
  List.Nodup.of_map (forget π t) (h.sublist (projected π t w))

/-- Contracting tree edges preserves the two occurrences of every
remaining generator, and removes every occurrence of the tree edges. -/
theorem collapsed_bijective (W:J→Word (Edge Q X)) (h:Function.Bijective (letterAt W)) :
    Function.Bijective (letterAt (fun j=>collapse π t (W j))) := by
  constructor
  · rintro ⟨j,i⟩ ⟨k,l⟩ eq
    change (collapse π t (W j)).get i=(collapse π t (W k)).get l at eq
    have sure (j:J) : (W j).Nodup :=
      List.nodup_iff_injective_get.mpr (fun a b e=>by
        have both : (⟨j,a⟩:Occ W)=⟨j,b⟩ := h.injective e
        simpa using both)
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp ((kept π t _ _).mp (List.get_mem _ i))
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp ((kept π t _ _).mp (List.get_mem _ l))
    have full : (⟨j,a⟩:Occ W)=⟨k,b⟩ := h.injective (ha.trans ((congrArg (forget π t) eq).trans hb.symm))
    have same := congrArg Sigma.fst full
    change j=k at same; subst k
    have indices := (collapsed_nodup π t _ (sure j)).injective_get eq
    cases indices; rfl
  · intro a
    obtain ⟨⟨j,i⟩,hi⟩ := h.2 (forget π t a)
    have mem : forget π t a∈W j := hi ▸ List.get_mem (W j) i
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((kept π t (W j) a).mpr mem)
    exact ⟨⟨j,k⟩,hk⟩

#print axioms collapsed_bijective
end WellNestedWordProblem.SurfaceGraph.Schreier
