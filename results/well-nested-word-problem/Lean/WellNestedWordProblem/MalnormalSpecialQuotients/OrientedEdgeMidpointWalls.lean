import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedBoundaryMatching
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedCollarProperness
import WellNestedWordProblem.MalnormalSpecialQuotients.CosetWallFamilies

/-! The midpoint of an edge has the common edge walls with
both bank indices and both orientations. Duplication preserves
properness and the stabilizer of each indexed wall. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry.Walls
noncomputable section

variable {H K S : Type} [Group H] [MulAction H K] [MulAction H S]

abbrev OrientedEdgeWall (K : Type) := (K×Bool)×Bool

@[instance_reducible] def orientedEdgeWallAction : MulAction H (OrientedEdgeWall K) where
  smul h w := ((h • w.1.1,w.1.2),w.2)
  one_smul w := Prod.ext (Prod.ext (one_smul H _) rfl) rfl
  mul_smul a b w := Prod.ext (Prod.ext (mul_smul a b _) rfl) rfl

def orientedEdgeWallSide (side : K→S→Bool) : OrientedEdgeWall K→S→Bool :=
  boundarySideWithOrientation (fun w=>side w.1)

theorem oriented_edge_wall_side_moves (side : K→S→Bool)
    (natural : ∀ (h : H) w x,side (h • w) (h • x)=side w x) :
    letI := orientedEdgeWallAction (H:=H) (K:=K)
    ∀ (h : H) w x,orientedEdgeWallSide side (h • w) (h • x)=orientedEdgeWallSide side w x := by
  let _ := orientedEdgeWallAction (H:=H) (K:=K)
  rintro h ⟨⟨w,s⟩,t⟩ x
  change (if t then side (h • w) (h • x) else !side (h • w) (h • x))=
    (if t then side w x else !side w x)
  rw [natural]

theorem oriented_edge_wall_stabilizer (w : OrientedEdgeWall K) :
    letI := orientedEdgeWallAction (H:=H) (K:=K)
    MulAction.stabilizer H w=MulAction.stabilizer H w.1.1 := by
  let _ := orientedEdgeWallAction (H:=H) (K:=K)
  ext h
  change ((h • w.1.1,w.1.2),w.2)=w ↔ h • w.1.1=w.1.1
  exact ⟨fun eq=>congrArg (fun z : OrientedEdgeWall K=>z.1.1) eq,fun eq=>Prod.ext (Prod.ext eq rfl) rfl⟩

theorem oriented_edge_wall_orbit_bank (bank : HasOrbitBank (⊤ : Subgroup H) (Set.univ : Set K)) :
    letI := orientedEdgeWallAction (H:=H) (K:=K)
    HasOrbitBank (⊤ : Subgroup H) (Set.univ : Set (OrientedEdgeWall K)) := by
  let _ := orientedEdgeWallAction (H:=H) (K:=K)
  obtain ⟨I,finite,f,cover⟩ := bank
  let _ : Finite I := finite
  refine ⟨OrientedEdgeWall I,inferInstance,(fun w=>((f w.1.1,w.1.2),w.2)),?_⟩
  apply Set.eq_univ_of_forall
  rintro ⟨⟨w,s⟩,t⟩
  obtain ⟨i,g,read⟩ := cover.symm ▸ Set.mem_univ w
  exact ⟨((i,s),t),g,Prod.ext (Prod.ext read rfl) rfl⟩

theorem oriented_edge_separator_membership (side : K→S→Bool) (x y : S) (w : OrientedEdgeWall K) :
    w∈physicalSeparators (orientedEdgeWallSide side) x y↔w.1.1∈physicalSeparators side x y := by
  obtain ⟨⟨w,s⟩,t⟩ := w
  cases t <;> simp [physicalSeparators,orientedEdgeWallSide,boundarySideWithOrientation]

theorem oriented_edge_separators_finite (side : K→S→Bool) (x y : S)
    (finite : (physicalSeparators side x y).Finite) :
    (physicalSeparators (orientedEdgeWallSide side) x y).Finite := by
  let lift (w : OrientedEdgeWall {w : K // w∈physicalSeparators side x y}) :
      OrientedEdgeWall K := ((w.1.1.val,w.1.2),w.2)
  let _ := finite.to_subtype
  apply (Set.finite_range lift).subset
  rintro ⟨⟨w,s⟩,t⟩ read
  exact ⟨((⟨w,(oriented_edge_separator_membership side x y _).mp read⟩,s),t),rfl⟩

theorem oriented_edge_wall_separation_proper (side : K→S→Bool) (o : S)
    (natural : ∀ (h : H) w x,side (h • w) (h • x)=side w x)
    (locallyFinite : ∀ x y,(physicalSeparators side x y).Finite)
    (proper : ∀ R,{h : H | (physicalSeparators side o (h • o)).ncard≤R}.Finite) :
    ∀ x R,{h : H | (physicalSeparators (orientedEdgeWallSide side) x (h • x)).ncard≤R}.Finite := by
  let _ := orientedEdgeWallAction (H:=H) (K:=K)
  have finite (x y : S) := oriented_edge_separators_finite side x y (locallyFinite x y)
  apply proper_wall_separation_at_every_site (orientedEdgeWallSide side)
    (oriented_edge_wall_side_moves side natural) finite o
  intro R
  apply (proper R).subset
  intro h near
  let f (k : K) : OrientedEdgeWall K := ((k,false),true)
  have inside : f '' physicalSeparators side o (h • o)⊆
      physicalSeparators (orientedEdgeWallSide side) o (h • o) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (oriented_edge_separator_membership side o (h • o) _).mpr hw
  have le := Set.ncard_le_ncard inside (finite o (h • o))
  rw [Set.ncard_image_of_injective _ (show Function.Injective f from
    fun _ _ h=>congrArg (fun z : OrientedEdgeWall K=>z.1.1) h)] at le
  exact le.trans near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.oriented_edge_wall_separation_proper
