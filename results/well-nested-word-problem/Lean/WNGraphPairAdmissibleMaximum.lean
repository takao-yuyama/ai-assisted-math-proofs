import WNGraphPairIrreduciblePieces
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type}

abbrev IrredStars (w:Multiword I E) := RoseStars (cyclicNext w) (cyclicDir w) Piece.Irreducible
def system (w:Multiword I E) : SplitPattern (IrredStars w) E (Tag w) :=
  catalog _ _ Piece.Irreducible

/-- Realized normalized Euler characteristic of a locally constrained
source. Every boundary step is a directed edge in the very graph whose
Euler characteristic is being optimized. -/
structure Maximum (w:Multiword I E) where
  count : IrredStars w→ℕ
  gluing : Gluing (system w).ordinary.table count
  degree : ℕ
  positive : 0<degree
  sheets : ∀t,Nat.card ((system w).ordinary.Occupied count t)=degree
  cells : ∀s:IrredStars w,Piece.Irreducible ((system w).core s)
  lifts : ∀t (u:(system w).ordinary.Occupied count t),∃edge:(system w).Edge count,edge.1=(cyclicDir w t).1 ∧
    if (cyclicDir w t).2 then (system w).initial edge=(system w).turnVertex u ∧
      (system w).terminal gluing edge=(system w).turnVertex ((system w).ordinary.step gluing t u)
    else (system w).terminal gluing edge=(system w).turnVertex u ∧
      (system w).initial edge=(system w).turnVertex ((system w).ordinary.step gluing t u)
  maximal : ∀(x:IrredStars w→ℕ) (_:Gluing (system w).ordinary.table x) (d:ℕ),0<d →
    (∀t,Nat.card ((system w).ordinary.Occupied x t)=d) →
      ((Nat.card ((system w).Edge x):ℚ)-Nat.card ((system w).V x))/d≤
        ((Nat.card ((system w).Edge count):ℚ)-Nat.card ((system w).V count))/degree

/-- Starting from a free-group pair with no relative free splitting,
choose a marking and construct an admissible source of maximal rank
in its finite Whitehead catalogue. Neither a seed graph nor feasibility
of a gluing system is assumed. -/
theorem admissible_maximum [Fintype I] [Fintype E] [Nontrivial E] (w:Multiword I E) (irred:¬HasFreeSplitting w) :
    ∃v:Multiword I E,Represents w v ∧ Nonempty (Maximum v) := by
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
  obtain ⟨x,g,n,hn,covers,walks,wins⟩:=(system v).maximal_source base (fun j=>j.val.1.property.2) s hf hs
  exact ⟨v,rep,⟨⟨x,g,n,hn,covers,fun j=>j.val.1.property.1,walks,wins⟩⟩⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.admissible_maximum
