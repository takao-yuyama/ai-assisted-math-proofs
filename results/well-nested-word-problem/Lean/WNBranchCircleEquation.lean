import WNBranchBlueStep

/-! For a fixed derivable red tuple, its alternating circular product
with every derivable blue exterior is the identity. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
open WellNestedMCFG WNPlane.Contexts
open WellNestedWordProblem.PathCoefficients.Branch (values)
variable {T N G : Type} [Group G]

def weight (e : T→G) (red : ℕ→G) (p : ℕ×List T) := red p.1*(p.2.map e).prod

private theorem compute (e : T→G) (red : ℕ→G) (w : List (T⊕ℕ)) :
    (w.map (Sum.elim e red)).prod=((parse w).front.map e).prod*((parse w).afters.map (weight e red)).prod := by
  induction w with
  | nil => simp [parse]
  | cons t w ih => cases t with
    | inl a => simpa only [List.map_cons,List.prod_cons,parse,Sum.elim_inl,mul_assoc] using congrArg (e a*·) ih
    | inr i => simpa only [List.map_cons,List.prod_cons,parse,List.map_nil,List.prod_nil,one_mul,Sum.elim_inr,weight,mul_assoc] using congrArg (red i*·) ih

private theorem circular_product (e : T→G) (red : ℕ→G) (pre : List T)
    {l : List (ℕ×List T)} (ne : l≠[]) :
    ((trailing pre l).map (weight e red)).prod=(l.map (weight e red)).prod*(pre.map e).prod := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons p l ih =>
    cases l with
    | nil => simp [trailing,weight,List.map_append,List.prod_append,mul_assoc]
    | cons q l => simpa only [trailing,List.map_cons,List.prod_cons,mul_assoc] using congrArg (weight e red p*·) (ih (by simp))

private theorem render_values (e : T→G) (r : Tuple T) (w : List (T⊕ℕ)) :
    ((w.flatMap (block (fun t => [t]) r)).map e).prod=
      (w.map (Sum.elim e (fun i => ((r.getD i []).map e).prod))).prod := by
  induction w with
  | nil => rfl
  | cons t w ih => cases t with
    | inl x => exact congrArg (e x*·) ih
    | inr j => change ((r.getD j []++_).map e).prod=_; rw [List.map_append,List.prod_append]; exact congrArg (((r.getD j []).map e).prod*·) ih

theorem actual_circle {Γ : Grammar T N} (wn : Γ.WellNested) (terminal : T→G)
    (unit : ∀w∈Γ.language,(w.map terminal).prod=1) {a O} (ctx : Branch Γ a O)
    (r : Tuple T) (red : Γ.Derives a r) :
    ((List.range (Γ.arity a)).map (fun i =>
      ((r.getD i []).map terminal).prod*(((exterior O).getD i []).map terminal).prod)).prod=1 := by
  let w := O.flatten
  let v (i : ℕ) := ((r.getD i []).map terminal).prod
  let gaps := circle w
  have ord : gaps.map Prod.fst=List.range (Γ.arity a) := (circle_keys w).trans (branch_order wn ctx)
  have ok : (w.map (Sum.elim terminal v)).prod=1 :=
    (render_values terminal r w).symm.trans (unit _ (accepts ctx r red))
  have nonempty : (parse w).afters≠[] := by
    intro no
    have eq := congrArg List.length ((keys w).trans (branch_order wn ctx))
    simp [no] at eq
    exact (Nat.ne_of_gt (Γ.arity_pos a)) eq.symm
  rw [compute] at ok
  have rotated : (gaps.map (weight terminal v)).prod=1 := by
    rw [show (gaps.map (weight terminal v)).prod=_ from circular_product terminal v (parse w).front nonempty]
    exact mul_eq_one_comm.mp ok
  rw [←ord,List.map_map]
  convert rotated using 2
  apply List.map_congr_left
  intro p hp
  have loc : (exterior O).getD p.1 []=p.2 := indexed ord p hp
  simp only [Function.comp_def,loc,weight,v]

#print axioms actual_circle
end WellNestedWordProblem.OrderedBranch.Circular
