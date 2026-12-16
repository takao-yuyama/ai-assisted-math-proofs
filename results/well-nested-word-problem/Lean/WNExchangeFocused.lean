import WNExchangeCells
import WNExchangeMinority

/-! A mixed node in a designated expansion tree, with its heavy exchange
family. Unmarked terminal runs attached to the cells may include the other
roots and the material outside the designated occurrences. -/
namespace WellNestedWordProblem.Exchange.Focused
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Minority
variable {T : Type}

theorem focused_at {L:WellNestedMCFG.Language T} {k B s m k₁ D:Nat}
    (grammar:WellNestedWordProblem.Exchange.Cells.FixedGrid L k B s m k₁ D) :
    ∀ {n d : Nat} (t : Tree d (Fin (s+1))), (∀ r, Within (.leaf r) t) →
    ∀ (order : Fin (s+1) → List (Fin m)),
    (∀ r, (order r).Perm (List.finRange m)) → 2*k < s+1 →
    2*B*(2*k*(s+1)) < (s+1)*m → 2*(2*k*(s+1)) < (s+1)*m → 2 ≤ (s+1)*m →
    ∀ (I : Type) [Fintype I] (mark : T) (payload : I → Fin (s+1) × Fin m → List T)
      (weight : I → ℝ), (∀ x, 0 ≤ weight x) → 0 < ∑ x, weight x →
    (∀ x y j, (payload x j).length = (payload y j).length) →
    let keys := route (List.finRange (s+1)) order
    let cell := fun x j => markCell mark (payload x j)
    let word := fun x => keys.flatMap (cell x)
    (∀ x, (word x).length = n) → (∀ x, (word x).map Prod.fst ∈ L) →
    ∃ (E : Finset I) (flags : Fin (s+1) × Fin m → List Bool) (c : Fin m) (f : Fin d → Tree d (Fin (s+1))) (J : Finset (Fin d)) (b : Bool),
      E.Nonempty ∧
      (∑ x, weight x) ≤ (D*((n+1)*((k₁+1)*(((k₁+1)*((n+1)*(n+1))+1)^k₁))) : Nat) *
        (∑ x ∈ E, weight x) ∧
      (∀ x j, j ∈ keys → (flags j).length = (cell x j).length) ∧
      (∀ r, ∃ a, ∀ z∈flags (r,c), z=a) ∧
      Within (.node f) t ∧ 0<J.card ∧ 2*J.card < d+1 ∧
      (∀ j∈J, ∀ r, Within (.leaf r) (f j) → ∀ z∈flags (r,c), z=b) ∧
      (∀ j∉J, ∀ r, Within (.leaf r) (f j) → ∀ z∈flags (r,c), z=(!b)) ∧
      (∀ x ∈ E, ∀ y ∈ E, (WellNestedWordProblem.Exchange.Positions.overlay (keys.flatMap flags) (word x) (word y)).map Prod.fst ∈ L) := by
  intro n d t visits order perms rows lo hi many I _ mark payload weight pos event same keys cell word len unit
  obtain ⟨E,flags,c,i,b,ne,mass,width,pure,first,second,swap⟩ :=
    grammar order perms rows lo hi many I mark payload weight pos event same len unit
  obtain ⟨a,ha⟩ := ne
  have nonempty (r : Fin (s+1)) : ∃ bit, bit∈flags (r,c) := by
    have member : (r,c)∈keys := List.mem_flatMap.mpr ⟨r,List.mem_finRange _,
      List.mem_map.mpr ⟨c,(perms _).mem_iff.mpr (List.mem_finRange _),rfl⟩⟩
    have plen := width a (r,c) member
    exact List.exists_mem_of_length_pos (by rw [plen]; simp [markCell])
  obtain ⟨f,J,v,path,low,drop,on,off⟩ := record_drop t (fun r => flags (r,c)) visits nonempty pure
    i.castSucc i.succ b first second
  exact ⟨E,flags,c,f,J,v,⟨a,ha⟩,mass,width,pure,path,low,drop,on,off,swap⟩

theorem focused [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ k B D : Nat, 0 < k ∧ 0 < B ∧
    ∀ {s m n d : Nat} (t : Tree d (Fin (s+1))), (∀ r, Within (.leaf r) t) →
    ∀ (order : Fin (s+1) → List (Fin m)),
    (∀ r, (order r).Perm (List.finRange m)) → 2*k < s+1 →
    2*B*(2*k*(s+1)) < (s+1)*m → 2*(2*k*(s+1)) < (s+1)*m → 2 ≤ (s+1)*m →
    ∀ (I : Type) [Fintype I] (mark : T) (payload : I → Fin (s+1) × Fin m → List T)
      (weight : I → ℝ), (∀ x, 0 ≤ weight x) → 0 < ∑ x, weight x →
    (∀ x y j, (payload x j).length = (payload y j).length) →
    let keys := route (List.finRange (s+1)) order
    let cell := fun x j => markCell mark (payload x j)
    let word := fun x => keys.flatMap (cell x)
    (∀ x, (word x).length = n) → (∀ x, (word x).map Prod.fst ∈ L) →
    ∃ (E : Finset I) (flags : Fin (s+1) × Fin m → List Bool) (c : Fin m) (f : Fin d → Tree d (Fin (s+1))) (J : Finset (Fin d)) (b : Bool),
      E.Nonempty ∧
      (∑ x, weight x) ≤ (D*((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k))) : Nat) *
        (∑ x ∈ E, weight x) ∧
      (∀ x j, j ∈ keys → (flags j).length = (cell x j).length) ∧
      (∀ r, ∃ a, ∀ z∈flags (r,c), z=a) ∧
      Within (.node f) t ∧ 0<J.card ∧ 2*J.card < d+1 ∧
      (∀ j∈J, ∀ r, Within (.leaf r) (f j) → ∀ z∈flags (r,c), z=b) ∧
      (∀ j∉J, ∀ r, Within (.leaf r) (f j) → ∀ z∈flags (r,c), z=(!b)) ∧
      (∀ x ∈ E, ∀ y ∈ E, (WellNestedWordProblem.Exchange.Positions.overlay (keys.flatMap flags) (word x) (word y)).map Prod.fst ∈ L) := by
  obtain ⟨k,B,D,hk,hB,h⟩ := grammar_grid wn
  refine ⟨k,B,D,hk,hB,?_⟩
  intro s m n
  exact focused_at (k₁:=k) (D:=D) (fun {n}=>h (s:=s) (m:=m) (n:=n)) (n:=n)

#print axioms focused
end WellNestedWordProblem.Exchange.Focused
