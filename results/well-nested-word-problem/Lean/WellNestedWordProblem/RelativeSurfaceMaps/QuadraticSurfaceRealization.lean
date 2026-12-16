import WellNestedWordProblem.RelativeSurfaceMaps.ExpandQuadraticModel
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticLabelEnumeration

/-! Realize a finite orientable quadratic multiword by standard
compact surface models, retaining every named boundary. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon

set_option maxHeartbeats 2500000 in
private theorem models_aux (n : ℕ) :
    ∀ {X I : Type} (w : I → Word X) (L : List I), L.length ≤ n →
      L.Nodup → (∀ j, j ∈ L) → Quadratic (L.flatMap w) →
      Nonempty (StandardQuadraticModels w) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X I w L size distinct all quadratic
    cases L with
    | nil =>
      let _ : IsEmpty I := ⟨fun j => by simpa using all j⟩
      let M := empty (fun z : Empty => z.elim : Empty → Word X)
      exact ⟨M.conjugateRows (Equiv.equivOfIsEmpty _ _) (fun _ => 1) (fun z => isEmptyElim z)⟩
    | cons first L =>
      have head : first ∉ L := (List.nodup_cons.mp distinct).1
      have tailNo : L.Nodup := (List.nodup_cons.mp distinct).2
      by_cases cross : ∃ a ∈ w first, flip a ∈ L.flatMap w
      · obtain ⟨a,firstHit,oppositeHit⟩ := cross
        obtain ⟨other,otherMem,path⟩ := List.mem_flatMap.mp oppositeHit
        have different : first ≠ other := fun eq => head (eq ▸ otherMem)
        obtain ⟨before,after,order⟩ := List.append_of_mem otherMem
        obtain ⟨l,r,firstWord⟩ := List.append_of_mem firstHit
        obtain ⟨s,t,otherWord⟩ := List.append_of_mem path
        let u := r ++ l
        let v := t ++ s
        let T := before ++ after
        have permutation : (first :: L).Perm (first :: other :: T) := by
          rw [order]
          exact List.perm_middle.cons first
        have sorted := permutation.nodup_iff.mp distinct
        have sortedAll (j : I) : j ∈ first :: other :: T := permutation.mem_iff.mp (all j)
        have noFirst : first ∉ T := fun h => (List.nodup_cons.mp sorted).1 (by simp [h])
        have noOther : other ∉ T := (List.nodup_cons.mp (List.nodup_cons.mp sorted).2).1
        have rotated : ((first :: other :: T).flatMap w).Perm
            (a :: flip a :: ((u ++ v) ++ T.flatMap w)) := by
          rw [List.flatMap_cons,List.flatMap_cons,firstWord,otherWord]
          have turns := (List.perm_append_comm (l₁ := l) (l₂ := a::r)).append
            ((List.perm_append_comm (l₁ := s) (l₂ := flip a::t)).append
              (List.Perm.refl (T.flatMap w)))
          have gathering := (List.perm_middle (l₁ := u) (l₂ := v ++ T.flatMap w)
            (a := flip a)).cons a
          exact turns.trans (by
            simpa only [u,v,List.cons_append,List.append_assoc] using gathering)
        have hquad := quadratic.perm ((permutation.flatMap_right w).trans rotated)
        obtain ⟨combined,missing⟩ := remove_pair hquad
        obtain ⟨hu,hv,ht⟩ := parts a u v (T.map w) missing
        have away : ¬ uses (u ++ v) a.1 := by
          simpa only [uses_append,not_or] using And.intro hu hv
        let J := Polygon.Other other
        let root : J := ⟨first,different⟩
        let W : J → Word X := w ∘ Subtype.val
        let K := omitLabel other T noOther
        let rows := contractedRows a u v W root
        have noRoot : root ∉ K := by
          intro h
          have hit : root.val ∈ (omitLabel other T noOther).map Subtype.val :=
            List.mem_map_of_mem h
          rw [omitLabel_values] at hit
          exact noFirst hit
        have reducedNo : (root :: K).Nodup :=
          List.nodup_cons.mpr ⟨noRoot,omitLabel_nodup _ _ _ (List.nodup_cons.mp (List.nodup_cons.mp sorted).2).2⟩
        have reducedAll (j : J) : j ∈ root :: K := by
          by_cases eq : j = root
          · simp [eq]
          · apply List.mem_cons_of_mem
            apply omitLabel_mem other T noOther j
            have inTail := (List.mem_cons.mp (sortedAll j.val)).resolve_left
              (fun h => eq (Subtype.ext h))
            exact (List.mem_cons.mp inTail).resolve_left j.property
        have auxiliary : K.flatMap rows = trim a.1 (T.flatMap w) := by
          have hwords (j : J) (hj : j ∈ K) : rows j = trim a.1 (W j) := by
            have distinct : j ≠ root := fun eq => noRoot (eq ▸ hj)
            change (if j = root then trim a.1 (u ++ v) else trim a.1 (W j)) = _
            rw [ite_eq_right distinct]
          calc
            K.flatMap rows = K.flatMap (fun j => trim a.1 (W j)) := by
              apply List.flatMap_congr
              exact hwords
            _ = trim a.1 (K.flatMap W) := by
              change (K.map (fun j => trim a.1 (W j))).flatten = trim a.1 (K.map W).flatten
              rw [←trim_rows,List.map_map]
              rfl
            _ = trim a.1 (T.flatMap w) := by
              rw [omitLabel_flatMap other T noOther w]
        have reduced : Quadratic ((root :: K).flatMap rows) := by
          rw [List.flatMap_cons,auxiliary]
          change Quadratic ((if root = root then trim a.1 (u++v) else trim a.1 (W root)) ++ _)
          rw [ite_eq_left rfl,←trim_append]
          exact trim_quadratic _ _ combined missing
        have smaller : (root :: K).length < n := by
          have counted := permutation.length_eq
          simp only [List.length_cons] at counted size
          have len : K.length = T.length := omitLabel_length other T noOther
          simp only [List.length_cons,len]
          omega
        obtain ⟨M⟩ := ih (root :: K).length smaller rows (root :: K) le_rfl reducedNo reducedAll reduced
        have kept (j : J) (ne : j ≠ root) : ¬ uses (W j) a.1 := by
          have inTail := (List.mem_cons.mp (sortedAll j.val)).resolve_left
            (fun eq => ne (Subtype.ext eq))
          have inT : j.val ∈ T := (List.mem_cons.mp inTail).resolve_left j.property
          exact ht (W j) (List.mem_map_of_mem inT)
        obtain ⟨N⟩ := expand_paired_rows a u v W root away kept M
        let e := addLabelEquiv other PUnit
        let turn (j : I) := if j = first then value FreeGroup.of l
          else if j = other then value FreeGroup.of s else 1
        refine ⟨N.conjugateRows e.symm turn ?_⟩
        intro j
        obtain ⟨j,rfl⟩ := e.surjective j
        rw [e.symm_apply_apply]
        rcases j with j|j
        · by_cases same : j = root
          · subst j
            change value FreeGroup.of (w first) = turn first *
              value FreeGroup.of (expandedRows a u v W root (.inl root)) * (turn first)⁻¹
            rw [firstWord]
            simpa [turn,expandedRows,u] using
              (value_rotate_prefix (FreeGroup.of : X → FreeGroup X) l (a::r))
          · have differentFirst : j.val ≠ first := fun eq => same (Subtype.ext eq)
            change value FreeGroup.of (w j.val) = turn j.val *
              value FreeGroup.of (expandedRows a u v W root (.inl j)) * (turn j.val)⁻¹
            simp only [turn,ite_eq_right differentFirst,ite_eq_right j.property,expandedRows,ite_eq_right same,
              W,Function.comp_apply,one_mul,inv_one,mul_one]
        · change value FreeGroup.of (w other) = turn other *
            value FreeGroup.of (expandedRows a u v W root (.inr j)) * (turn other)⁻¹
          rw [otherWord]
          simpa [turn,different.symm,expandedRows,v] using
            (value_rotate_prefix (FreeGroup.of : X → FreeGroup X) s (flip a::t))
      · obtain ⟨localWord,tailWord,_⟩ := isolated (u := w first) (v := L.flatMap w) quadratic cross
        let K := omitLabel first L head
        let W : Other first → Word X := w ∘ Subtype.val
        have alone : StandardQuadraticModels (fun _ : Fin 1 => w first) := one _ localWord
        have keptAll (j : Other first) : j ∈ K := by
          exact omitLabel_mem first L head j ((List.mem_cons.mp (all j.val)).resolve_left j.property)
        have keptQuad : Quadratic (K.flatMap W) := by
          rwa [omitLabel_flatMap first L head w]
        have small : K.length < n := by
          have len : K.length = L.length := omitLabel_length first L head
          simp only [List.length_cons] at size
          omega
        obtain ⟨R⟩ := ih K.length small W K le_rfl (omitLabel_nodup _ _ _ tailNo) keptAll keptQuad
        let M := R.sum alone
        let e := addLabelEquiv first (Fin 1)
        refine ⟨M.conjugateRows e.symm (fun _ => 1) ?_⟩
        intro j
        obtain ⟨j,rfl⟩ := e.surjective j
        rw [e.symm_apply_apply,one_mul,inv_one,mul_one]
        cases j <;> rfl

/-- A finite orientable quadratic chart admits standard compact
surface models that retain all original labels. -/
theorem of_quadratic {X J : Type} [Fintype J] (w : J → Word X)
    (once : Function.Bijective (Schreier.letterAt w)) :
    Nonempty (StandardQuadraticModels w) := by
  classical
  let e := (Fintype.equivFin J).symm
  let L := List.ofFn e
  have all (j : J) : j ∈ L := List.mem_ofFn.mpr ⟨e.symm j,e.apply_symm_apply j⟩
  have no : L.Nodup := List.nodup_ofFn.mpr e.injective
  exact models_aux L.length w L le_rfl no all (WellNestedWordProblem.SurfaceGraph.Sewing.gathered w once L no all)

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

/-- Realize every quadratic chart by standard orientable surfaces
without changing its essentiality or its common peripheral degree. -/
theorem QuadraticFamily.admissible {H I : Type} [Group H] {target : I → H}
    (Q : QuadraticFamily target) : Nonempty (Admissible target) := by
  exact ⟨Q.toAdmissible (fun v =>
    (StandardQuadraticModels.of_quadratic (Q.piece v).word (Q.piece v).once).some)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.of_quadratic
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.QuadraticFamily.admissible
