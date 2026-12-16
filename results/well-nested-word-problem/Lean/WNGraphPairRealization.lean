import WNGraphPairAdmissibleMaximum
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type}
/-- A gluing with uniform positive boundary degree. The graph geometry
and its peripheral words only need these data. -/
structure Realization (w:Multiword I E) where
  count:IrredStars w→ℕ
  gluing:Gluing (system w).ordinary.table count
  degree:ℕ
  positive:0<degree
  sheets:∀t,Nat.card ((system w).ordinary.Occupied count t)=degree

def Maximum.realization {w:Multiword I E} (M:Maximum w) : Realization w :=
  ⟨M.count,M.gluing,M.degree,M.positive,M.sheets⟩
instance instCoeMaximumRealization {w:Multiword I E}:Coe (Maximum w) (Realization w):=⟨Maximum.realization⟩
end WellNestedWordProblem.GraphPair.Whitehead
