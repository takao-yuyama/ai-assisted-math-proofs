import WellNestedWordProblem.MalnormalSpecialQuotients.VertexWallBankAssembly

/-! Keep the base proper bank and the marked banks of every
incoming incidence with disjoint indices, including the two
incidences that project to the same HNN vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T J B : Type} [GroupLaw G] {ev : T→G} {m : Marking ev}
variable {I : J→Type} (banks : ∀ j,MarkedCutBank m (I j))

def incidentWallBank : MarkedCutBank m (Σ j,I j) where
  stabilizing j := (banks j.1).stabilizing j.2
  sign j := (banks j.1).sign j.2
  support j := (banks j.1).support j.2
  quasiconvex j := (banks j.1).quasiconvex j.2
  bank j := (banks j.1).bank j.2
  stable j := (banks j.1).stable j.2
  constant j := (banks j.1).constant j.2

def incidentWallEmbedding (j : J) : (banks j).Walls↪(incidentWallBank banks).Walls where
  toFun w := ⟨⟨j,w.1⟩,w.2⟩
  inj' := by
    rintro ⟨u,p⟩ ⟨v,q⟩ eq
    have h : u=v := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst eq)).2
    subst v
    exact congrArg (Sigma.mk u) (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)

theorem incident_wall_embedding_reads (j : J) (w : (banks j).Walls) (x : G) :
    (incidentWallBank banks).wallSide (incidentWallEmbedding banks j w) x=(banks j).wallSide w x := by
  obtain ⟨i,q⟩ := w
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective q
  rfl

theorem incident_wall_embedding_moves (j : J) (g : G) (w : (banks j).Walls) :
    letI := cosetWallAction (banks j).stabilizing
    letI := cosetWallAction (incidentWallBank banks).stabilizing
    incidentWallEmbedding banks j (g • w)=g • incidentWallEmbedding banks j w := by
  rfl

theorem vertex_bank_with_all_incident_walls_is_proper [Finite J] [∀ j,Finite (I j)] [Finite B]
    (base : MarkedCutBank m B)
    (proper : ∀ r,{g : G | (physicalSeparators base.wallSide 1 g).ncard≤r}.Finite) :
    ∀ r,{g : G | (physicalSeparators (base.sum (incidentWallBank banks)).wallSide 1 g).ncard≤r}.Finite :=
  base.sum_proper (incidentWallBank banks) proper

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.vertex_bank_with_all_incident_walls_is_proper
