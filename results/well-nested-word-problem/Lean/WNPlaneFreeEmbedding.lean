import WNPlaneCyclicReduction

/-! Bridge the cyclically reduced large-power theorem to the injectivity
of Mathlib's universal homomorphism out of the free group. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G I T : Type} [Group G]

private theorem spelling (x : FreeGroup I) : ∃w:List (I×ℤ),spell FreeGroup.of w=x := by
  classical
  have build (l : List (I×Bool)) : ∃w:List (I×ℤ),spell FreeGroup.of w=FreeGroup.mk l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons h l ih =>
      obtain ⟨i,b⟩ := h
      obtain ⟨w,hw⟩ := ih
      have cons : FreeGroup.mk ((i,b)::l)=FreeGroup.mk [(i,b)]*FreeGroup.mk l := rfl
      cases b with
      | true => refine ⟨(i,1)::w,?_⟩; rw [cons,←hw]; simp [spell,FreeGroup.of]
      | false =>
        refine ⟨(i,-1)::w,?_⟩
        rw [cons,←hw]
        change FreeGroup.of i^(-1:ℤ)*spell FreeGroup.of w=_
        rw [zpow_neg_one]; rfl
  obtain ⟨w,h⟩ := build x.toWord
  exact ⟨w,h.trans FreeGroup.mk_toWord⟩

private theorem exponent_letters (a : I→G) (p : I→ℕ) (z : I×ℤ) (hz : z.2≠0) :
    (a z.1^p z.1)^z.2∈(powered a p).letters := by
  obtain ⟨i,k⟩ := z
  cases k with
  | ofNat n =>
    refine ⟨(i,false),n,?_,?_⟩
    · change (n:ℤ)≠0 at hz; omega
    · simp [orientation,pow_mul]
  | negSucc n =>
    exact ⟨(i,true),n+1,by omega,by simp [orientation,zpow_negSucc,pow_mul,inv_pow]⟩

private theorem exponent_line (a : I→G) (p : I→ℕ) (pos : ∀i,0<p i) (z : I×ℤ) (hz : z.2≠0) :
    Related ((a z.1^p z.1)^z.2) (a z.1) := by
  have go (g:G) (n:ℕ) (n_pos:0<n) : Related (g^n) g := by simpa only [natPow_project] using WellNestedWordProblem.PowerRays.related_power g n_pos
  obtain ⟨i,k⟩ := z
  refine MullerSchupp.ParentCosets.related_trans ?_ (go (a i) (p i) (pos i))
  cases k with
  | ofNat n =>
    change (n:ℤ)≠0 at hz
    simpa only [Int.ofNat_eq_natCast,zpow_natCast] using go (a i^p i) n (by omega)
  | negSucc n =>
    rw [zpow_negSucc]; exact MullerSchupp.ParentCosets.related_trans (inverse_line _) (go _ _ (by omega))

theorem free_embedding [Finite I] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (a : I→G) (inf : ∀i,InfiniteOrder (a i))
    (apart : ∀i j,i≠j→¬Related (a i) (a j)) :
    ∃B:ℕ,0<B ∧ ∀p:I→ℕ,(∀i,B≤p i)→Function.Injective (FreeGroup.lift (fun i => a i^p i)) := by
  classical
  obtain ⟨B,positive,avoid⟩ := independent_powers tf m wp a inf
  refine ⟨B,positive,fun p above => ?_⟩
  let b (i:I) := a i^p i
  let f := FreeGroup.lift b
  have pos (i:I) := positive.trans_le (above i)
  have infinite (i:I) : ¬IsOfFinOrder (b i) := by
    have orig : ¬IsOfFinOrder (a i) := fun h => by
      obtain ⟨n,hn,e⟩ := h.exists_pow_eq_one; exact inf i n hn ((natPow_project _ _).trans e)
    simp [b,isOfFinOrder_pow,orig,ne_of_gt (pos i)]
  apply f.ker_eq_bot_iff.mp
  apply bot_unique
  intro g (unit : f g=1)
  change g=1
  by_contra ne
  obtain ⟨w,rfl⟩ := spelling g
  have image : f (spell FreeGroup.of w)=spell b w := by
    simp [spell,map_list_prod,List.map_map,Function.comp_def,f,FreeGroup.lift_apply_of]
  obtain ⟨l,nempty,nonzero,chain,one⟩ := cyclic_witness FreeGroup.of b infinite w ne (image.symm.trans unit)
  let term (s:I×ℤ) := b s.1^s.2
  apply avoid p above (l.map term)
  refine ⟨by simpa using nempty,?_,?_,one⟩
  · intro g hg; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact exponent_letters a p z (nonzero z hz)
  · rw [←List.map_append]
    apply (sep_chain _).mpr
    apply (List.isChain_map _).mpr
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at chain ⊢
    intro x y u v e equal
    have hx : x∈l := by have h : x∈l++l := e ▸ (by simp); simpa using h
    have hy : y∈l := by have h : y∈l++l := e ▸ (by simp); simpa using h
    exact apart _ _ (chain e)
      (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (exponent_line a p pos x (nonzero x hx)))
        (MullerSchupp.ParentCosets.related_trans equal (exponent_line a p pos y (nonzero y hy))))

#print axioms free_embedding
end WNPlane.ShortCoset
