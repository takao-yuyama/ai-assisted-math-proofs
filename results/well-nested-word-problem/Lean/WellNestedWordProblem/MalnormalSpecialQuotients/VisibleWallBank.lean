import WellNestedWordProblem.MalnormalSpecialQuotients.IndexedWallOrbitModels

/-! A wall that is constant on a group orbit can be removed without
changing its wall metric. This lets every retained wall determine an
actual transverse cut on a convex collar containing that orbit. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
noncomputable section

variable {G W : Type} [Group G] [MulAction G W]
variable (side : W→G→Bool)
variable (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x)

abbrev VisibleWall := {w : W // ∃ x y,side w x≠side w y}

@[instance_reducible] def visibleWallAction : MulAction G (VisibleWall side) where
  smul g w := ⟨g • w.val,by
    obtain ⟨x,y,h⟩ := w.property
    exact ⟨g*x,g*y,by simpa only [natural]⟩⟩
  one_smul w := Subtype.ext (one_smul _ w.val)
  mul_smul g h w := Subtype.ext (mul_smul g h w.val)

theorem visible_wall_stabilizer (w : VisibleWall side) :
    letI := visibleWallAction side natural
    MulAction.stabilizer G w=MulAction.stabilizer G w.val := by
  let _ := visibleWallAction side natural
  ext g
  change (g • w=w) ↔ (g • w.val=w.val)
  exact ⟨congrArg Subtype.val,fun h=>Subtype.ext h⟩

omit [Group G] [MulAction G W] in
theorem visible_wall_separators_finite (x y : G) (finite : (physicalSeparators side x y).Finite) :
    (physicalSeparators (fun (w : VisibleWall side)=>side w.val) x y).Finite :=
  finite.preimage Subtype.val_injective.injOn

omit [Group G] [MulAction G W] in
theorem visible_wall_separator_count (x y : G) :
    (physicalSeparators (fun (w : VisibleWall side)=>side w.val) x y).ncard=(physicalSeparators side x y).ncard := by
  have eq : (Subtype.val : VisibleWall side→W) ''
      physicalSeparators (fun (w : VisibleWall side)=>side w.val) x y=physicalSeparators side x y := by
    ext w
    exact ⟨fun ⟨u,hit,read⟩=>read ▸ hit,fun h=>⟨⟨w,x,y,h⟩,h,rfl⟩⟩
  rw [←eq,Set.ncard_image_of_injective _ Subtype.val_injective]

theorem visible_walls_have_orbit_bank (bank : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set W)) :
    letI := visibleWallAction side natural
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (VisibleWall side)) := by
  let _ := visibleWallAction side natural
  obtain ⟨I,finite,rep,cover⟩ := bank
  let _ := finite
  let J := {i : I // ∃ x y,side (rep i) x≠side (rep i) y}
  let r (i : J) : VisibleWall side := ⟨rep i.val,i.property⟩
  refine ⟨J,inferInstance,r,Set.eq_univ_of_forall ?_⟩
  intro w
  obtain ⟨i,h,read⟩ := cover.symm ▸ Set.mem_univ w.val
  obtain ⟨x,y,hxy⟩ := w.property
  let g := h.val
  have vx : side (rep i) (g⁻¹*x)=side w.val x := by
    have a := natural g (rep i) (g⁻¹*x)
    rw [mul_inv_cancel_left,show g • rep i=w.val from read] at a
    exact a.symm
  have vy : side (rep i) (g⁻¹*y)=side w.val y := by
    have a := natural g (rep i) (g⁻¹*y)
    rw [mul_inv_cancel_left,show g • rep i=w.val from read] at a
    exact a.symm
  exact ⟨⟨i,g⁻¹*x,g⁻¹*y,fun same=>hxy (vx.symm.trans (same.trans vy))⟩,h,Subtype.ext read⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.visible_walls_have_orbit_bank
