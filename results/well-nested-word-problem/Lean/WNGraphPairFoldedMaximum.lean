import WNGraphPairMiddleRank
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type}
/-- The normalized negative Euler characteristic here is that of the
immersed intermediate graph Δ. A source edge may have an extra block
coordinate and a source vertex may have an extra component coordinate. -/
structure FoldedMaximum (w:Multiword I E) extends Realization w where
  maximal:∀(x:IrredStars w→ℕ) (_:Gluing (system w).ordinary.table x) (d:ℕ),0<d →
    (∀t,Nat.card ((system w).ordinary.Occupied x t)=d) →
      ((Nat.card ((system w).MiddleEdge x):ℚ)-Nat.card (Vertices x))/d≤
      ((Nat.card ((system w).MiddleEdge count):ℚ)-Nat.card (Vertices count))/degree

instance instCoeFoldedMaximumRealization {w:Multiword I E}:Coe (FoldedMaximum w) (Realization w):=⟨FoldedMaximum.toRealization⟩

theorem folded_maximum [Fintype I] [Fintype E] [Nontrivial E] (w:Multiword I E) (irred:¬HasFreeSplitting w) :
    ∃v:Multiword I E,Represents w v ∧ Nonempty (FoldedMaximum v) := by
  classical
  obtain ⟨v,rep,min⟩:=minimize w
  have ns:¬SplitsBasis v:=fun h=>irred (free_splitting rep h)
  have full:=support_of_nonsplit ns
  have conn:=connected min full ns
  have noncut:=no_cut_vertex min conn
  obtain ⟨i,d,mem,_⟩:=full (Classical.arbitrary E)
  obtain ⟨k,_⟩:=List.mem_iff_get.mp mem
  let base:Tag v:=⟨i,k⟩
  have seed (p:RosePiece v) (h:FullRose (cyclicNext v) (cyclicDir v) p) : Piece.Irreducible p :=
    full_irreducible h full conn noncut (immersed min)
  obtain ⟨s,hf,hs⟩:=seed_star (cyclicNext v) (cyclicDir v) base Piece.Irreducible seed
  let _ : Fintype (IrredStars v):=Fintype.ofFinite _
  obtain ⟨x,g,n,pos,sheets,wins⟩:=(system v).maximal_middle base (fun j=>j.val.1.property.2) s hf hs
  exact ⟨v,rep,⟨{count:=x,gluing:=g,degree:=n,positive:=pos,sheets:=sheets,maximal:=wins}⟩⟩

#print axioms folded_maximum
end WellNestedWordProblem.GraphPair.Whitehead
