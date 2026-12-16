import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedWallSites

/-! A finite frame group makes every marked site visible on a
single transitive orbit. The frame rotates a finite index of
copies of each wall, preserving the distinguished copy on the
original group. -/
namespace WellNestedWordProblem.Geometry.Walls

noncomputable section

variable {G Q X W I : Type} [Group G] [Group Q] [MulAction G X] [MulAction G W]
variable (side : W → X → Bool) (anchor : I → X) (tag : I → Option W) (slot : Q → I)

@[instance_reducible] def markedFrameWallAction : MulAction (G×Q) (W×Q) where
  smul g w := (g.1 • w.1,g.2*w.2)
  one_smul w := Prod.ext (one_smul G w.1) (one_mul w.2)
  mul_smul g h w := Prod.ext (mul_smul g.1 h.1 w.1) (mul_assoc g.2 h.2 w.2)

def framedWallSide (w : W×Q) (x : G×Q) : Bool :=
  wallOnMarkedSite side anchor tag w.1 (x.1,slot (w.2⁻¹*x.2))

theorem framed_wall_side_equivariant
    (natural : ∀ (g : G) w x,side (g • w) (g • x)=side w x) (g : G×Q) (w : W×Q) (x : G×Q) :
    letI := markedFrameWallAction (G:=G) (Q:=Q) (W:=W)
    framedWallSide side anchor tag slot (g • w) (g*x)=framedWallSide side anchor tag slot w x := by
  change wallOnMarkedSite side anchor tag (g.1 • w.1) (g.1*x.1,slot ((g.2*w.2)⁻¹*(g.2*x.2)))=_
  have read : (g.2*w.2)⁻¹*(g.2*x.2)=w.2⁻¹*x.2 := by group
  rw [read]
  exact marked_wall_sites_equivariant side anchor tag natural g.1 w.1 (x.1,slot (w.2⁻¹*x.2))

theorem framed_distinguished_wall_partitions_are_distinct (onto : Function.Surjective slot)
    (allTagged : ∀ w : W,∃ (i : I) (g : G) (z : W),tag i=some z ∧ g • z=w)
    (plain : ∀ i : I,∃ j : I,anchor j=anchor i ∧ tag j=none)
    {w v : W} (ne : w≠v) :
    (∃ x : G×Q,framedWallSide side anchor tag slot (w,1) x≠framedWallSide side anchor tag slot (v,1) x) ∧
    (∃ x : G×Q,framedWallSide side anchor tag slot (w,1) x=framedWallSide side anchor tag slot (v,1) x) := by
  obtain ⟨⟨a,neq⟩,⟨b,eq⟩⟩ := marked_wall_partitions_are_distinct side anchor tag allTagged plain ne
  obtain ⟨p,atP⟩ := onto a.2
  obtain ⟨q,atQ⟩ := onto b.2
  refine ⟨⟨(a.1,p),?_⟩,⟨(b.1,q),?_⟩⟩
  · simpa only [framedWallSide,inv_one,one_mul,atP,Prod.eta] using neq
  · simpa only [framedWallSide,inv_one,one_mul,atQ,Prod.eta] using eq

theorem framed_wall_separators_finite [Finite Q]
    (old : ∀ x y : X,{w : W | side w x≠side w y}.Finite)
    (a b : G×Q) : {w : W×Q | framedWallSide side anchor tag slot w a≠framedWallSide side anchor tag slot w b}.Finite := by
  let F (q : Q) := {w : W | wallOnMarkedSite side anchor tag w (a.1,slot (q⁻¹*a.2))≠
    wallOnMarkedSite side anchor tag w (b.1,slot (q⁻¹*b.2))}
  have each (q : Q) : (F q).Finite := marked_wall_separators_are_finite side anchor tag old _ _
  have all : (⋃ q : Q,(fun w : W=>(w,q)) '' F q).Finite := Set.finite_iUnion (fun q=>(each q).image _)
  apply all.subset
  intro w sep
  exact Set.mem_iUnion.mpr ⟨w.2,w.1,sep,Prod.eta _⟩

theorem permutations_supply_all_slots [Nonempty I] (i : I) :
    Function.Surjective (fun e : Equiv.Perm I=>e i) := by
  classical
  exact fun j=>⟨Equiv.swap i j,Equiv.swap_apply_left i j⟩

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.framed_distinguished_wall_partitions_are_distinct
