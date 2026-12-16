import WNExchangeRenderedFamily

/-! The heavy record supplies a simultaneous donor choice on every entire
row. The same mask on two actual spellings gives an evaluated mixed root
and an explicit exterior term. -/
namespace WellNestedWordProblem.Exchange.ColoredRecord
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.RootRendering WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.FrameRecord WellNestedWordProblem.Exchange.FramedOverlay WellNestedWordProblem.Exchange.Positions
open WellNestedWordProblem.Exchange.Mixed (signed)
variable {d B : Nat} {sg : Fin d→Bool} {g : Grid d sg} {T G I : Type} [Group G] [Fintype I]
variable {e : T→G} {mark : T} {sp : I→Aux g→List T} {cs : I→Row g→Bool→Col g→List T}
variable {ex : I→List T} {wt : I→ℝ}

theorem all_keys (g : Grid d sg) (k : Key g) : k∈keys g := by
  rw [keys,←g.aligned]
  apply List.mem_flatMap.mpr
  refine ⟨k.1,List.mem_finRange _,List.mem_map.mpr ⟨k.2,?_,rfl⟩⟩
  cases dir : g.render.orientation k.1 <;> simp [WellNestedWordProblem.Exchange.RowOrder.order,dir]

theorem coloring (R : Record g e mark sp cs ex wt B) :
    ∃ col : Row g→Bool, (∀i,∀v∈R.flags (i,R.column),v=col i) ∧
    (∀j∈R.minor,∀i,Within (.leaf i) (R.kids j) → col i=R.side) ∧
    (∀j∉R.minor,∀i,Within (.leaf i) (R.kids j) → col i=(!R.side)) := by
  choose col hc using R.purity
  obtain ⟨x,_hx⟩ := R.nonempty
  have exists_entry (i : Row g) : ∃v,v∈R.flags (i,R.column) := by
    apply List.exists_mem_of_length_pos
    rw [R.widths x _ (all_keys g _)]
    simp [markCell]
  refine ⟨col,hc,?_,?_⟩
  · intro j hj i hi; obtain ⟨v,hv⟩ := exists_entry i; exact (hc i _ hv).symm.trans (R.on j hj i hi _ hv)
  · intro j hj i hi; obtain ⟨v,hv⟩ := exists_entry i; exact (hc i _ hv).symm.trans (R.off j hj i hi _ hv)

def width (g : Grid d sg) (spell : Aux g→List T) (cell : Row g→Bool→Col g→List T) :=
  (frame (left g spell) (rowCells g cell) (right g spell) g.last).length

theorem paired (R : Record g e mark sp cs ex wt B) (one : e mark=1) (x y : I) (hx : x∈R.event) (hy : y∈R.event)
    (col : Row g→Bool) (pure : ∀i,∀v∈R.flags (i,R.column),v=col i) (common : sp x=sp y)
    (unchanged : ∀ k : Key g,k.2≠R.column → rowCells g (cs x) k=rowCells g (cs y) k)
    (last_size : (rowCells g (cs x) g.last).length=(rowCells g (cs y) g.last).length)
    (a b : Col g→G) (ops : List (Fin d)→Op d G) (sign : ∀p,(ops p).sign=sg)
    (aux : ∀p,(∀i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (sp x p)=signed p.2
      (supply ops (fun i => if col i then ((List.finRange g.m).map b).prod else ((List.finRange g.m).map a).prod) p.1))
    (old : ∀i s c, WellNestedWordProblem.Exchange.Word.value e (cs x i s c)=signed s (a c))
    (donor : ∀i s c, WellNestedWordProblem.Exchange.Word.value e (cs y i s c)=signed s (b c)) :
    evaluate ops (fun i => if col i then ((List.finRange g.m).map b).prod else ((List.finRange g.m).map a).prod) g.tree *
      WellNestedWordProblem.Exchange.Word.value e (overlay ((R.flags g.last).tail.drop (width g (sp x) (cs x))) (ex x) (ex y))=1 := by
  have wx := R.widths x
  have wy := R.widths y
  have exch := R.swap x hx y hy
  rw [←common] at wy exch
  have how (k : Key g) (_ : k∈keys g) : rowCells g (cs x) k=rowCells g (cs y) k ∨ ∀t∈R.flags k,t=col k.1 := by
    by_cases h : k.2=R.column
    · exact Or.inr (by rcases k with ⟨r,c⟩; dsimp at h; subst c; exact pure r)
    · exact Or.inl (unchanged k h)
  have hit := received e mark one g.prior g.last g.fresh (left g (sp x)) (right g (sp x))
    (rowCells g (cs x)) (rowCells g (cs y)) (ex x) (ex y) R.flags (fun k => col k.1) wx wy last_size how exch
  let mix (i : Row g) (s : Bool) (c : Col g) := if col i then cs y i s c else cs x i s c
  let val (i : Row g) (c : Col g) := if col i then b c else a c
  have hval (i : Row g) : ((List.finRange g.m).map (val i)).prod =
      if col i then ((List.finRange g.m).map b).prod else ((List.finRange g.m).map a).prod := by
    cases h : col i <;> simp [val,h]
  have read := g.render.reads T G e ops sign (sp x) mix val
    (fun p h => by simpa only [hval] using aux p h)
    (fun i s c => by cases h : col i <;> simp [val,mix,h,old,donor])
  rw [g.aligned] at read
  change WellNestedWordProblem.Exchange.Word.value e ((keys g).flatMap (frame (left g (sp x)) (fun k => if col k.1 then rowCells g (cs y) k else rowCells g (cs x) k)
    (right g (sp x)))) = _ at read
  simp only [hval] at read
  rw [←read]; exact hit

#print axioms paired
end WellNestedWordProblem.Exchange.ColoredRecord
