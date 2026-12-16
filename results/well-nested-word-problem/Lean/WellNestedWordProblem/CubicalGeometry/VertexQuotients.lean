import WellNestedWordProblem.CubicalGeometry.FreeSeparation

/-! A finite quotient of a virtually free vertex group simultaneously
keeps each finitely generated incident subgroup separate from any
prescribed finite collection of outside cosets. Finite-index passage
uses the ordinary normal core of the explicit finite Schreier cover. -/
namespace WellNestedWordProblem.CubicalGeometry.Schreier
variable {G:Type} [Group G]

private theorem inside_fg (F H:Subgroup G) [F.FiniteIndex] (fg:H.FG) : (H.subgroupOf F).FG := by
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr fg
  let swap : F.subgroupOf H→*H.subgroupOf F :=
    ⟨⟨fun x=>⟨⟨x.val.val,x.property⟩,x.val.property⟩,rfl⟩,fun _ _=>rfl⟩
  apply (Group.fg_iff_subgroup_fg _).mp
  apply Group.fg_of_surjective (f:=swap)
  exact fun y=>⟨⟨⟨y.val.val,y.property⟩,y.val.property⟩,rfl⟩

theorem one_coset (F:Subgroup G) [F.FiniteIndex] [IsFreeGroup F] (H:Subgroup G) (fg:H.FG)
    (g:G) (outside:g∉H) : ∃N:FiniteIndexNormalSubgroup G,∀h∈H,h⁻¹*g∉N := by
  classical
  by_cases exists_ : ∃h∈H,h⁻¹*g∈F
  · obtain ⟨w,wh,wf⟩ := exists_
    let f:F := ⟨w⁻¹*g,wf⟩
    have far : f∉H.subgroupOf F := by
      intro mem
      apply outside
      simpa [f] using H.mul_mem wh mem
    obtain ⟨L,fin,sub,miss⟩ := separable (H.subgroupOf F) (inside_fg F H fg) {f}
      (by intro y hy; rwa [Finset.mem_singleton.mp hy])
    let lifted := L.map F.subtype
    let _ : lifted.FiniteIndex := ⟨by
      rw [show lifted=L.map F.subtype from rfl,Subgroup.index_map_subtype]
      exact Nat.mul_ne_zero fin.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=F))⟩
    let N := FiniteIndexNormalSubgroup.ofSubgroup lifted.normalCore
    refine ⟨N,?_⟩
    intro h hh hn
    obtain ⟨v,vl,eq⟩ := lifted.normalCore_le hn
    change v.val=h⁻¹*g at eq
    have prod : (f*v⁻¹).val=w⁻¹*h := by change (w⁻¹*g)*(v.val)⁻¹=_; rw [eq]; group
    have member : f*v⁻¹∈H.subgroupOf F := show (f*v⁻¹).val∈H by rw [prod]; exact H.mul_mem (H.inv_mem wh) hh
    exact miss f (by simp) (by simpa using L.mul_mem (sub member) vl)
  · refine ⟨FiniteIndexNormalSubgroup.ofSubgroup F.normalCore,?_⟩
    intro h hh hn
    exact exists_ ⟨h,hh,F.normalCore_le hn⟩

/-- The ambient finite quotient separates all the named bad cosets at
once, even when several incident subgroups are involved. -/
theorem finite_quotient (F:Subgroup G) [F.FiniteIndex] [IsFreeGroup F] (requests:List (Subgroup G×G))
    (fg:∀r∈requests,r.1.FG) (bad:∀r∈requests,r.2∉r.1) :
    ∃N:FiniteIndexNormalSubgroup G,∀r∈requests,
      QuotientGroup.mk' N.toSubgroup r.2∉r.1.map (QuotientGroup.mk' N.toSubgroup) := by
  have common : ∃N:FiniteIndexNormalSubgroup G,∀r∈requests,∀h∈r.1,h⁻¹*r.2∉N := by
    induction requests with
    | nil => exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤,by simp⟩
    | cons r rs ih =>
      obtain ⟨L,keep⟩ := one_coset F r.1 (fg r (by simp)) r.2 (bad r (by simp))
      obtain ⟨M,rest⟩ := ih (fun x hx=>fg x (by simp [hx])) (fun x hx=>bad x (by simp [hx]))
      refine ⟨L⊓M,?_⟩
      intro x hx h hh inside
      rcases List.mem_cons.mp hx with rfl|mem
      · exact keep h hh inside.1
      · exact rest _ mem h hh inside.2
  obtain ⟨N,all⟩ := common
  refine ⟨N,?_⟩
  intro r hr yes
  obtain ⟨x,hx,eq⟩ := yes
  exact all r hr x hx (QuotientGroup.eq.mp eq)

#print axioms one_coset
#print axioms finite_quotient
end WellNestedWordProblem.CubicalGeometry.Schreier
