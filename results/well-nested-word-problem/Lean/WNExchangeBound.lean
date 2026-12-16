import WNExchangeSample

/-! The polynomial maximum-atom bound deduced from grammar interchange. -/
namespace WellNestedWordProblem.Exchange.Bound
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Sample WellNestedWordProblem.Exchange.Probability
variable {G T U : Type} [Group G]

private theorem spelling_length {s m : Nat} (f : U → List T) (same : ∀ x y, (f x).length = (f y).length)
    (x y : Edge s m → U) (r : Option (Fin s)) (c : Fin m) :
    (spelling f x r c).length = (spelling f y r c).length := by
  cases r with
  | none => rfl
  | some r => exact same _ _

private theorem forget_marks (e : T → G) (a : List (T × Bool)) :
    value (fun p : T × Bool => e p.1) a = value e (a.map Prod.fst) := by
  simp [value,List.map_map,Function.comp_def]

/-- For any finite event of assignments producing identity words, the event's
probability is at most a grammar polynomial in the total word length times
the maximal single-coordinate atom. -/
theorem event_bound_at (e:T→G) {k B s m k₁ D:Nat}
    (grid:WellNestedWordProblem.Exchange.Cells.FixedGrid {w | value e w=1} k B s m k₁ D) :
    ∀ {n : Nat} (order : Fin (s+1) → List (Fin m)), (∀ r, (order r).Perm (List.finRange m)) →
    2*k < s+1 → 2*B*(2*k*(s+1)) < (s+1)*m → 2*(2*k*(s+1)) < (s+1)*m → 2 ≤ (s+1)*m →
    ∀ (U : Type) [Fintype U] (mark : T) (pos neg : U → List T)
      (w : Edge s m → U → ℝ) (δ : ℝ) (A : Finset (Edge s m → U)),
    (∀ x y, (pos x).length = (pos y).length) → (∀ x y, (neg x).length = (neg y).length) →
    Function.Injective (fun u => value e (pos u)) → (∀ u, value e (neg u) = (value e (pos u))⁻¹) →
    (∀ i x, 0 ≤ w i x) → (∀ i, ∑ x, w i x = 1) → 0 ≤ δ → (∀ i x, w i x ≤ δ) →
    let keys := route (List.finRange (s+1)) order
    let word := fun x => keys.flatMap (fun p => markCell mark (payload pos neg x p))
    (∀ x ∈ A, (word x).length = n) → (∀ x ∈ A, value e ((word x).map Prod.fst) = 1) →
    (∑ x ∈ A, ∏ i, w i (x i)) ≤ (D*((n+1)*((k₁+1)*(((k₁+1)*((n+1)*(n+1))+1)^k₁))) : Nat)*δ := by
  classical
  intro n order perms rows inside outside many U inst mark pos neg w δ A
    uniformP uniformN inject rev nonnegative normalize hδ bound keys word size accepts
  let wt (x : Edge s m → U) := ∏ j, w j (x j)
  let C := D*((n+1)*((k₁+1)*(((k₁+1)*((n+1)*(n+1))+1)^k₁)))
  change ∑ x ∈ A, wt x ≤ (C : ℝ)*δ
  have ma : ∑ x : ↥A, wt x.val = ∑ x ∈ A, wt x := Finset.sum_coe_sort _ _
  by_cases ha : 0 < ∑ x : ↥A, wt x.val
  · have uniform (x y : ↥A) (j : Cell s m) :
        (payload pos neg x.val j).length = (payload pos neg y.val j).length := by
      simp only [payload,List.length_append,spelling_length neg uniformN x.val y.val,
        spelling_length pos uniformP x.val y.val]
    obtain ⟨E,flags,c,i,t,_,mass,width,_,above,below,swap⟩ :=
      grid order perms rows inside outside many ↥A mark (fun x => payload pos neg x.val)
        (fun x => wt x.val) (fun x => Finset.prod_nonneg (fun j _ => nonnegative _ _))
        ha uniform (fun x => size _ x.property) (fun x => accepts _ x.property)
    let F := E.image Subtype.val
    have esum : ∑ x ∈ F, wt x = ∑ x ∈ E, wt x.val :=
      Finset.sum_image (f := wt) Subtype.val_injective.injOn
    have unq (x : Edge s m → U) (hx : x ∈ F) (y : Edge s m → U) (hy : y ∈ F)
        (frozen : ∀ j, j ≠ (i,c) → x j = y j) : x (i,c) = y (i,c) := by
      obtain ⟨xa,hxa,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ya,hya,rfl⟩ := Finset.mem_image.mp hy
      have arrives (r : Fin (s+1)) : (r,c) ∈ keys := List.mem_flatMap.mpr
        ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨c,(perms r).mem_iff.mpr (List.mem_finRange _),rfl⟩⟩
      apply edge_forced e mark pos neg inject rev keys
        (route_nodup _ _ (List.nodup_finRange _) (fun r _ => (perms r).nodup_iff.mpr (List.nodup_finRange _)))
        i c (arrives _) (arrives _) flags t above below _ _ frozen (width xa) (width ya)
      rw [forget_marks,forget_marks,accepts _ xa.property]
      exact (swap xa hxa ya hya).symm
    have upper : ∑ x ∈ F, wt x ≤ δ := forget_coordinate (fun _ : Edge s m => U) (i,c)
      w F δ nonnegative normalize (bound _) hδ unq
    rw [←ma]
    exact mass.trans (mul_le_mul_of_nonneg_left (esum ▸ upper) (Nat.cast_nonneg C))
  · exact ma ▸ (le_of_not_gt ha).trans (mul_nonneg (Nat.cast_nonneg C) hδ)

theorem event_bound [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w = 1}) :
    ∃ k B D : Nat, 0 < k ∧ 0 < B ∧
    ∀ {s m n : Nat} (order : Fin (s+1) → List (Fin m)), (∀ r, (order r).Perm (List.finRange m)) →
    2*k < s+1 → 2*B*(2*k*(s+1)) < (s+1)*m → 2*(2*k*(s+1)) < (s+1)*m → 2 ≤ (s+1)*m →
    ∀ (U : Type) [Fintype U] (mark : T) (pos neg : U → List T)
      (w : Edge s m → U → ℝ) (δ : ℝ) (A : Finset (Edge s m → U)),
    (∀ x y, (pos x).length = (pos y).length) → (∀ x y, (neg x).length = (neg y).length) →
    Function.Injective (fun u => value e (pos u)) → (∀ u, value e (neg u) = (value e (pos u))⁻¹) →
    (∀ i x, 0 ≤ w i x) → (∀ i, ∑ x, w i x = 1) → 0 ≤ δ → (∀ i x, w i x ≤ δ) →
    let keys := route (List.finRange (s+1)) order
    let word := fun x => keys.flatMap (fun p => markCell mark (payload pos neg x p))
    (∀ x ∈ A, (word x).length = n) → (∀ x ∈ A, value e ((word x).map Prod.fst) = 1) →
    (∑ x ∈ A, ∏ i, w i (x i)) ≤ (D*((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k))) : Nat)*δ := by
  obtain ⟨k,B,D,hk,hB,h⟩ := grammar_grid wn
  refine ⟨k,B,D,hk,hB,?_⟩
  intro s m n
  exact event_bound_at e (k₁:=k) (D:=D) (fun {n}=>h (s:=s) (m:=m) (n:=n)) (n:=n)

#print axioms event_bound
end WellNestedWordProblem.Exchange.Bound
