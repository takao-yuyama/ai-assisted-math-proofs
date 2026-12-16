import WNGraphPairLineElements
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay Function
variable {I E B:Type} [Fintype I] [DecidableEq E] [Fintype E] [Nontrivial E] [Finite B] [DecidableEq B]
variable (w:Multiword I E) (min:Minimal w) (f:FreeGroup E→*FreeGroup B) (g:FreeGroup B) (b:B→Bool)
abbrev Lines:=IndexedLine (cyclicNext w) (cyclicDir w)
def cutLine (u:Lines w):Prop:=¬EqualEnds b g (f (lineElement _ _ (immersed_multicycle min) u))

theorem cut_at (x:FreeGroup E) (t:Tag w):
    cutLine w min f g b (lineOf _ _ x t) ↔ ¬EqualEnds b (g*f x) (f (elevationWord w t)):=by
  unfold cutLine
  apply not_congr
  rw [←conjugate_ends b g,←conjugate_ends b (g*f x),label_at,map_mul,map_mul,map_inv]
  change EqualEnds b 1 (g*(f x*f (elevationWord w t)*(f x)⁻¹)*g⁻¹) ↔ _
  rw [show g*(f x*f (elevationWord w t)*(f x)⁻¹)*g⁻¹=(g*f x)*f (elevationWord w t)*(g*f x)⁻¹ by group]

/-- If a cut separates the ends of any indexed peripheral line, it also
separates the ends of a different line in the same vertex. -/
theorem distinct_cut (ns:¬HasFreeSplitting w) (inj:Injective f) (u:Lines w) (red:cutLine w min f g b u):
    ∃v:Lines w,v≠u ∧ cutLine w min f g b v:=by
  induction u using Quotient.inductionOn with | _ p=>
    rcases p with ⟨y,t₀⟩
    change cutLine w min f g b (lineOf _ _ y t₀) at red
    have hit:=(cut_at w min f g b y t₀).mp red
    obtain ⟨x,t,apart,hit'⟩:=second_crossing w min ns f inj (g*f y) b t₀ hit
    let u₀:=lineOf (cyclicNext w) (cyclicDir w) 1 t₀
    let v:=lineOf (cyclicNext w) (cyclicDir w) x t
    refine ⟨y•v,?_,?_⟩
    · intro eq
      have start:y•u₀=lineOf (cyclicNext w) (cyclicDir w) y t₀:=by simp [u₀]
      have h:y•v=y•u₀:=eq.trans start.symm
      exact apart ((same_line _ _ (immersed_multicycle min) x t₀ t).mp ((MulAction.injective y h).symm))
    · change cutLine w min f g b (lineOf _ _ (y*x) t)
      apply (cut_at w min f g b (y*x) t).mpr
      simpa only [map_mul,mul_assoc] using hit'

#print axioms distinct_cut
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
