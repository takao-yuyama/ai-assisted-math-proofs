import WNTwoCellCount
import WNExchangeCommuting

/-! A one-cut bound on arbitrary fixed-length product fibres, with no
assumption on the growth or algebraic structure of the ambient group. -/
namespace WellNestedWordProblem.OneCut
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Sample WellNestedWordProblem.Exchange.Commuting
variable {T G : Type} [Group G]

private theorem forget (e : T→G) (w : List (T×Bool)) :
    value (fun p : T×Bool => e p.1) w=value e (w.map Prod.fst) := by
  simp [value,List.map_map,Function.comp_def]

/-- The fixed number of independent cells and the polynomial on the right
are chosen before the subset of assignments and its spellings. -/
theorem grammar_fiber [Finite T] [Nonempty T] (e : T→G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w=1}) :
    ∃ (K : Type) (_ : Fintype K) (keys : List K) (k D : Nat),
      keys.Nodup ∧ (∀ j, j∈keys) ∧ 2≤keys.length ∧
      ∀ (U : Type) [Fintype U] (mark : T) (payload : K→U→List T)
        (A : Finset (K→U)) (n : Nat),
        (∀ j x y, (payload j x).length=(payload j y).length) →
        (∀ j, Function.Injective (fun z => value e (payload j z))) →
        let word (x : K→U) := keys.flatMap (fun j => markCell mark (payload j (x j)))
        (∀ x∈A,(word x).length=n) → (∀ x∈A,value e ((word x).map Prod.fst)=1) →
        A.card ≤ factor k D n*(Fintype.card U)^(keys.length-2) := by
  classical
  obtain ⟨k,B,D,hk,hB,grid⟩ := grammar_grid wn
  let s := 2*k
  let m := 4*(B+1)*k+2
  let rs := List.finRange (s+1)
  let cs := List.finRange m
  let keys := route rs (fun _ => cs)
  have kl : keys.length = (s+1)*m := by
    simpa [keys,rs,cs] using route_length rs (fun _ => cs) m (by simp [cs])
  have nd : keys.Nodup := route_nodup _ _ (List.nodup_finRange _) (fun _ _ => List.nodup_finRange _)
  have mem (j : Cell s m) : j ∈ keys := List.mem_flatMap.mpr
    ⟨j.1,List.mem_finRange _,List.mem_map.mpr ⟨j.2,List.mem_finRange _,rfl⟩⟩
  have inb : 2*B*(2*k*(s+1)) < (s+1)*m := by
    have h : 4*B*k<m := by dsimp [m]; nlinarith
    simpa only [show 2*B*(2*k*(s+1))=(s+1)*(4*B*k) by ring] using Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos s)
  have outb : 2*(2*k*(s+1)) < (s+1)*m := by
    have h : 4*k<m := by dsimp [m]; nlinarith
    simpa only [show 2*(2*k*(s+1))=(s+1)*(4*k) by ring] using Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos s)
  have many : 2≤(s+1)*m := (show 2≤m by dsimp [m]; omega).trans (Nat.le_mul_of_pos_left m (Nat.succ_pos s))
  refine ⟨Cell s m,inferInstance,keys,k,D,nd,mem,kl ▸ many,?_⟩
  intro U _ mark payload A n uniform sep word sizes accepted
  by_cases empty : A=∅
  · simp [empty]
  let : Nonempty A := Finset.Nonempty.to_subtype (Finset.nonempty_iff_ne_empty.mpr empty)
  let letter := fun p : T×Bool => e p.1
  let frag := fun j z => markCell mark (payload j z)
  obtain ⟨E,flags,c,i,t,_,bound,width,_,pa,pb,swap⟩ :=
    grid (n:=n) (s:=s) (m:=m) (fun _ => cs) (fun _ => List.Perm.refl _) (by simp [s]) inb outb many
      A mark (fun x j => payload j (x.val j)) (fun _ => 1) (by simp) (by simpa using Finset.nonempty_iff_ne_empty.mpr empty)
      (fun x y j => uniform _ _ _) (fun x => sizes _ x.property) (fun x => accepted _ x.property)
  let E' := E.image Subtype.val
  have ef (x : Cell s m→U) (h : x∈E') : ∃ z∈E, (z.val : Cell s m→U)=x := Finset.mem_image.mp h
  have converse : E'.card=E.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hbound : A.card ≤ factor k D n*E'.card := by
    rw [converse]
    exact_mod_cast (show (A.card:ℝ) ≤ (factor k D n:ℝ)*E.card from by simpa [factor] using bound)
  refine hbound.trans (Nat.mul_le_mul_left _ ?_)
  rw [kl,show (s+1)*m=Fintype.card (Cell s m) by simp [Cell]]
  have ne : (i.castSucc,c) ≠ (i.succ,c) := by
    intro h
    have h' := congrArg (fun z : Cell s m => z.1.val) h
    simp at h'
  have local_sep (j : Cell s m) : Function.Injective (fun z => value letter (frag j z)) := by
    intro x y he
    apply sep j
    have v (z) : value letter (frag j z)=e mark*value e (payload j z) := by
      simp [value,letter,frag,markCell,List.map_map,Function.comp_def]
    change value letter (frag j x)=value letter (frag j y) at he
    rw [v,v] at he
    exact mul_left_cancel he
  apply WellNestedWordProblem.TwoCellCount.card_bound letter keys nd (i.castSucc,c) (i.succ,c) ne (mem _) (mem _)
    frag local_sep E' flags t pa pb
  · intro x hx j hj
    obtain ⟨z,hz,rfl⟩ := ef _ hx
    exact width z j hj
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := ef _ hx
    exact (forget e _).trans (accepted _ z.property)
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := ef _ hx
    obtain ⟨w,hw,rfl⟩ := ef _ hy
    exact (forget e _).trans (swap z hz w hw)

#print axioms grammar_fiber
end WellNestedWordProblem.OneCut
