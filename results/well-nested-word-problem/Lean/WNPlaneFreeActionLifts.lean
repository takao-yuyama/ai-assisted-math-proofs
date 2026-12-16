import WNPlaneActionCosets

/-! Lift any finite list of actions to freely generating elements. The
large powers can be chosen congruent to one modulo the respective
orders of the original actions. -/
namespace WNPlane.FreeLift
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG MapDirections
attribute [local instance] WNPlane.projectInstance
variable {F G P T I:Type} [Group F] [Group G] [Group P] [Group.FG F]

theorem distinct_representatives [Finite I] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) (act:F→*P) (periodic:∀x:F,IsOfFinOrder (act x)) (orig:I→F) :
    ∃v:I→F,(∀i,act (v i)=act (orig i)) ∧ (∀i,InfiniteOrder (f (v i))) ∧
      ∀i j,i≠j→¬Related (f (v i)) (f (v j)) := by
  classical
  let _ := Fintype.ofFinite I
  have build (S:Finset I) : ∃v:I→F,(∀i∈S,act (v i)=act (orig i) ∧ InfiniteOrder (f (v i))) ∧
      ∀i∈S,∀j∈S,i≠j→¬Related (f (v i)) (f (v j)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨orig,by simp,by simp⟩
    | @insert i S fresh ih =>
      obtain ⟨v,live,distinct⟩ := ih
      let zs := S.toList.map (fun j => f (v j))
      have mem (j:I) (hj:j∈S) : f (v j)∈zs := List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩
      have inf (z:G) (hz:z∈zs) : InfiniteOrder z := by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        exact (live _ (Finset.mem_toList.mp hj)).2
      obtain ⟨x,actx,ix,avoid⟩ := avoid_representative tf m wp f large act periodic (orig i) zs inf
      let u := Function.update v i x
      have same (j:I) (hj:j∈S) : u j=v j := Function.update_of_ne (show j≠i from fun e => fresh (e ▸ hj)) ..
      have atI : u i=x := Function.update_self ..
      refine ⟨u,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|h
        · rw [atI]; exact ⟨actx,ix⟩
        · rw [same _ h]; exact live _ h
      · intro j hj k hk ne
        rcases Finset.mem_insert.mp hj with rfl|js <;> rcases Finset.mem_insert.mp hk with rfl|ks
        · contradiction
        · rw [atI,same k ks]; exact avoid _ (mem _ ks)
        · rw [same j js,atI]; exact fun r => avoid _ (mem _ js) (MullerSchupp.ParentCosets.related_symm r)
        · rw [same j js,same k ks]; exact distinct _ js _ ks ne
  obtain ⟨v,good,sep⟩ := build Finset.univ
  exact ⟨v,fun i => (good _ (Finset.mem_univ _)).1,fun i => (good _ (Finset.mem_univ _)).2,
    fun i j => sep _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩

theorem free_lifts [Finite I] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) (act:F→*P) (periodic:∀x:F,IsOfFinOrder (act x)) (orig:I→F) :
    ∃v:I→F,(∀i,act (v i)=act (orig i)) ∧ Function.Injective (f.comp (FreeGroup.lift v)) := by
  obtain ⟨u,equal,inf,sep⟩ := distinct_representatives tf m wp f large act periodic orig
  obtain ⟨B,_,free⟩ := ShortCoset.free_embedding tf m wp (fun i => f (u i)) inf sep
  let d (i:I) := orderOf (act (u i))
  let p (i:I) := d i*B+1
  have enough (i:I) : B≤p i := by
    have h := Nat.le_mul_of_pos_left B (periodic (u i)).orderOf_pos
    dsimp [p,d]; omega
  let v (i:I) := u i^p i
  refine ⟨v,?_,?_⟩
  · intro i
    simp [v,p,d,pow_add,pow_mul,equal]
  · have eq : f.comp (FreeGroup.lift v)=FreeGroup.lift (fun i => (f (u i))^p i) := by
      ext i; simp [FreeGroup.lift_apply_of,v]
    rw [eq]; exact free p enough

#print axioms free_lifts
end WNPlane.FreeLift
