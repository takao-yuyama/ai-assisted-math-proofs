import WNExchangeColoredRecord

/-! The two genuine grammar interchanges at each corner pair yield the
lower-degree signed equation at their common selected tree node. -/
namespace WellNestedWordProblem.Exchange.GrammarCorners
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.ColoredRecord WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.Exchange.Address WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.CornerNode
variable {d B : Nat} {sg : Fin d→Bool} {g : Grid d sg} {G T I : Type} [Group G] [Fintype I]
variable {e : T→G} {mark : T} {sp : I→Aux g→List T} {cs : I→Row g→Bool→Col g→List T} {ex : I→List T} {wt : I→ℝ}

def product (a : Col g→G) := ((List.finRange g.m).map a).prod

structure Pair (R : Record g e mark sp cs ex wt B) (x y : I) (ops : List (Fin d)→Op d G) (a b : Col g→G) : Prop where
  base : x∈R.event
  donor : y∈R.event
  common : sp x=sp y
  elsewhere : ∀ k : Key g,k.2≠R.column → rowCells g (cs x) k=rowCells g (cs y) k
  last_size : (rowCells g (cs x) g.last).length=(rowCells g (cs y) g.last).length
  signs : ∀p,(ops p).sign=sg
  auxiliary : ∀ p,(∀i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (sp x p)=signed p.2 (supply ops (fun _ => 1) p.1)
  original : ∀i s c,WellNestedWordProblem.Exchange.Word.value e (cs x i s c)=signed s (a c)
  alternate : ∀i s c,WellNestedWordProblem.Exchange.Word.value e (cs y i s c)=signed s (b c)
  fixed_base : ∀q,(ops q).apply (fun _ => product a)=product a
  fixed_new : ∀q,(ops q).apply (fun _ => product b)=product b

private theorem Pair.at_color {R : Record g e mark sp cs ex wt B} {x y : I} {ops : List (Fin d)→Op d G} {a b : Col g→G}
    (p : Pair R x y ops a b) (one : e mark=1) (col : Row g→Bool) (pure : ∀i,∀v∈R.flags (i,R.column),v=col i) :
    evaluate ops (fun i => if col i then product b else product a) g.tree *
      WellNestedWordProblem.Exchange.Word.value e (WellNestedWordProblem.Exchange.Positions.overlay ((R.flags g.last).tail.drop (width g (sp x) (cs x))) (ex x) (ex y))=1 := by
  apply paired R one x y p.base p.donor col pure p.common p.elsewhere p.last_size a b ops p.signs _ p.original p.alternate
  intro z nonrow
  have ha := p.auxiliary z nonrow
  rcases z with ⟨tag,b'⟩
  cases tag with
  | row i => exact False.elim (nonrow i rfl)
  | left a | right a | coefficient a j => exact ha

private theorem width_eq {R : Record g e mark sp cs ex wt B} (x y : I) (same : ex x=ex y) :
    width g (sp x) (cs x)=width g (sp y) (cs y) := by
  have wx := R.widths x g.last (all_keys g _)
  have wy := R.widths y g.last (all_keys g _)
  have eq := wx.symm.trans wy
  simpa [width,payload,WellNestedWordProblem.Exchange.FrameRecord.payload,WellNestedWordProblem.Exchange.Cells.markCell,same] using eq

theorem four (R : Record g e mark sp cs ex wt B) (one : e mark=1)
    {path : List (Fin d)} (atP : At path (.node R.kids) g.tree)
    (x y x' y' : I) (a b : Col g→G) (o O : List (Fin d)→Op d G) (f : Fin d→G)
    (p : Pair R x y o a b) (q : Pair R x' y' O a b) (tail₀ : ex x=ex x') (tail₁ : ex y=ex y')
    (coeff₀ : (o path).coeff=f) (coeff₁ : (O path).coeff=f) (outside : ∀j,j≠path → o j=O j) :
    let base := if R.side then product a else product b
    let fresh := if R.side then product b else product a
    F base (o path).u (o path).v fresh (jobs f sg R.minor)=F base (O path).u (O path).v fresh (jobs f sg R.minor) := by
  intro base fresh
  obtain ⟨col,pure,on,off⟩ := coloring R
  let row (i : Row g) := if col i then product b else product a
  have picks (j : Fin d) (i : Row g) (mem : Within (.leaf i) (R.kids j)) :
      row i=if j∈R.minor then fresh else base := by
    by_cases yes : j∈R.minor
    · cases h : R.side <;> simp [row,on j yes i mem,h,yes,fresh]
    · cases h : R.side <;> simp [row,off j yes i mem,h,yes,base]
  have tailShape := width_eq (R:=R) x x' tail₀
  have eq₀ := p.at_color one col pure
  have eq₁ := q.at_color one col pure
  rw [←tailShape,←tail₀,←tail₁] at eq₁
  apply WellNestedWordProblem.Exchange.CornerNode.four atP R.minor row base fresh o O f sg coeff₀ (p.signs _) coeff₁ (q.signs _) picks _ _ _ _ outside _ eq₀ eq₁
  all_goals intro j
  · cases h : R.side <;> simp [base,h,p.fixed_base,p.fixed_new]
  · cases h : R.side <;> simp [fresh,h,p.fixed_base,p.fixed_new]
  · cases h : R.side <;> simp [base,h,q.fixed_base,q.fixed_new]
  · cases h : R.side <;> simp [fresh,h,q.fixed_base,q.fixed_new]

#print axioms four
end WellNestedWordProblem.Exchange.GrammarCorners
