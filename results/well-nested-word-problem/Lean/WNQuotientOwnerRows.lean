import WNQuotientIndependentRows

/-! Each heavy region gives a row with many marks. A row can serve at
most as many regions as it contains marks. Applying independent row
selection on the image of this assignment isolates the chosen regions
from all other selected rows, including rows touched without a mark. -/
namespace WellNestedWordProblem.Quotient.OwnerRows
variable {J Q:Type} [Fintype J] [Fintype Q] [DecidableEq J]

theorem select (near:Q→Finset J) (marks:Q→J→ℕ) (D M p:ℕ) (pos:0<M)
    (size:∀q,(near q).card≤D) (touch:∀q i,0<marks q i→i∈near q)
    (heavy:∀q,M≤∑i,marks q i) (cap:∀i,(∑q,marks q i)≤p) :
    ∃S:Finset J,∃owner:S→Q,Fintype.card Q≤(p*2^(D+1))*S.card ∧
      ∀i:S,i.val∈near (owner i) ∧ M≤D*marks (owner i) i ∧
        ∀j∈S,j≠i.val→j∉near (owner i) := by
  classical
  have total (q:Q) : (∑i∈near q,marks q i)=∑i,marks q i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ absent
    exact Nat.eq_zero_of_not_pos (fun h => absent (touch q i h))
  have witness (q:Q) : ∃i∈near q,0<marks q i ∧ M≤D*marks q i := by
    have full := heavy q
    rw [←total] at full
    have live : (near q).Nonempty := by
      by_contra! empty
      rw [empty,Finset.sum_empty] at full
      omega
    obtain ⟨x,hx,top⟩ := Finset.exists_max_image _ (marks q) live
    have bound := Finset.sum_le_sum top
    simp only [Finset.sum_const,smul_eq_mul] at bound
    have est := full.trans (bound.trans (Nat.mul_le_mul_right _ (size q)))
    exact ⟨x,hx,Nat.pos_of_mul_pos_left (pos.trans_le est),est⟩
  choose row meets mark enough using witness
  let R := Finset.univ.image row
  have inR (q:Q) : row q∈R := Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
  have cover : Fintype.card Q≤R.card*p := calc
    Fintype.card Q = ∑_q:Q,(1:ℕ) := by simp
    _ ≤ ∑q:Q,marks q (row q) := Finset.sum_le_sum (fun q _ => mark q)
    _ = ∑i∈R,∑q:Q,if i=row q then marks q i else 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
      simp [inR]
    _ ≤ ∑_i∈R,p := Finset.sum_le_sum (fun i _ => le_trans (Finset.sum_le_sum (fun q _ => by split <;> omega)) (cap i))
    _ = R.card*p := by simp
  have has (i:R) : ∃q:Q,row q=i.val := by
    obtain ⟨q,_,e⟩ := Finset.mem_image.mp i.property
    exact ⟨q,e⟩
  choose raw assigned using has
  let excluded (i:R) := Finset.univ.filter (fun j:R => j.val∈near (raw i) ∧ j≠i)
  have no (i:R) : i∉excluded i := by simp [excluded]
  have bound (i:R) : (excluded i).card≤D :=
    (Finset.card_le_card_of_injOn (fun j:R => j.val) (fun j h => (Finset.mem_filter.mp h).2.1)
      Subtype.val_injective.injOn).trans (size _)
  obtain ⟨pick,totalRows,apart⟩ := WellNestedWordProblem.Quotient.IndependentRows.select excluded D no bound
  let emb : R↪J := ⟨Subtype.val,Subtype.val_injective⟩
  let S := pick.map emb
  have selectPre (i:S) : ∃j∈pick,j.val=i.val := Finset.mem_map.mp i.property
  choose back inside point using selectPre
  refine ⟨S,fun i => raw (back i),?_,?_⟩
  · rw [Fintype.card_coe] at totalRows
    have bound' := cover.trans (Nat.mul_le_mul_right p totalRows)
    simpa [S,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound'
  · intro i
    have e : row (raw (back i))=i.val := (assigned _).trans (point i)
    refine ⟨e ▸ meets _,e ▸ enough _,?_⟩
    intro j hj ne hit
    let u:S := ⟨j,hj⟩
    have diff : back u≠back i := fun equal => ne ((point u).symm.trans ((congrArg Subtype.val equal).trans (point i)))
    have avoid : back u∈excluded (back i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(point u) ▸ hit,diff⟩
    exact Finset.disjoint_left.mp (apart (back i) (inside i)) avoid (inside u)

#print axioms select
end WellNestedWordProblem.Quotient.OwnerRows
