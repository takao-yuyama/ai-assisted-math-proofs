import WellNestedWordProblem.MalnormalSpecialQuotients.InducedLocalWallGeometry

/-! Read an induced chart at an actual endpoint. Transporting
the chart to this endpoint conjugates the stabilizer action
by the same transporter used for vertex sheets. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {G V : Type} [Group G] [MulAction G V]
variable {W P : Orbit G V→Type}
variable [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (W i)]
variable [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (P i)]
local notation "r" => (Quotient.out : Orbit G V→V)

def inducedChartPoint (F : Orbit G V→Type)
    [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (F i)]
    (v : V) : F (vertexClass G v) ↪ InducedFamily (G:=G) r F :=
  letI := inducedFamilyAction (G:=G) r F
  (inducedFamilyBaseEmbedding F (vertexClass G v)).trans (MulAction.toPerm (vertexTransport G v)).toEmbedding

theorem induced_chart_point_at_vertex (F : Orbit G V→Type)
    [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (F i)]
    (v : V) (x : F (vertexClass G v)) :
    inducedFamilyVertex (G:=G) r F (inducedChartPoint F v x)=v := by
  let _ := inducedFamilyAction (G:=G) r F
  change inducedFamilyVertex (G:=G) r F (vertexTransport G v •
    inducedFamilyBase (G:=G) r F (vertexClass G v) x)=v
  rw [induced_family_vertex_moves,induced_family_base_at_vertex,vertex_transport_smul]

theorem induced_chart_point_range (F : Orbit G V→Type)
    [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (F i)]
    (v : V) (x : InducedFamily (G:=G) r F) :
    x∈Set.range (inducedChartPoint F v)↔inducedFamilyVertex (G:=G) r F x=v := by
  constructor
  · rintro ⟨z,rfl⟩
    exact induced_chart_point_at_vertex F v z
  · intro where_
    let _ := inducedFamilyAction (G:=G) r F
    let t := vertexTransport G v
    have atBase : inducedFamilyVertex (G:=G) r F (t⁻¹ • x)=r (vertexClass G v) := by
      rw [induced_family_vertex_moves,where_]
      exact (congrArg (t⁻¹ • ·) (vertex_transport_smul G v)).symm.trans (inv_smul_smul ..)
    obtain ⟨z,gets⟩ := (induced_family_over_representative F (vertexClass G v) _).mp atBase
    refine ⟨z,?_⟩
    change t • inducedFamilyBaseEmbedding F (vertexClass G v) z=x
    rw [gets,smul_inv_smul]

theorem induced_chart_point_moves (F : Orbit G V→Type)
    [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (F i)]
    {g : G} {v : V} (fix : g • v=v) (x : F (vertexClass G v)) :
    letI := inducedFamilyAction (G:=G) r F
    inducedChartPoint F v (vertexCocycle G g v • x)=g • inducedChartPoint F v x := by
  let _ := inducedFamilyAction (G:=G) r F
  let t := vertexTransport G v
  let h := vertexCocycle G g v
  have read : t*h.val=g*t := by
    rw [vertex_cocycle_of_fixed fix]
    change t*(t⁻¹*g*t)=g*t
    group
  change t • inducedFamilyBase (G:=G) r F (vertexClass G v) (h • x)=
    g • (t • inducedFamilyBase (G:=G) r F (vertexClass G v) x)
  rw [←induced_family_base_moves,←mul_smul,←mul_smul,read]

theorem induced_chart_sign_reads (side : ∀ i,W i→P i→Bool)
    (natural : ∀ i (h : MulAction.stabilizer G i.out) w x,side i (h • w) (h • x)=side i w x)
    (v : V) (w : W (vertexClass G v)) (x : P (vertexClass G v)) :
    inducedFamilySign (G:=G) r side (inducedChartPoint W v w) (inducedChartPoint P v x)=side _ w x := by
  let _ := inducedFamilyAction (G:=G) r W
  let _ := inducedFamilyAction (G:=G) r P
  change inducedFamilySign (G:=G) r side
    (vertexTransport G v • inducedFamilyBase (G:=G) r W (vertexClass G v) w)
    (vertexTransport G v • inducedFamilyBase (G:=G) r P (vertexClass G v) x)=side _ w x
  rw [induced_family_sign_moves r side natural]
  exact induced_family_sign_in_one_position r side _ (QuotientGroup.mk 1) w x

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_chart_point_moves
