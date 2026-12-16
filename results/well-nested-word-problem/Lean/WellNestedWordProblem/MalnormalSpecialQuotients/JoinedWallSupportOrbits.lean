import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! A finite family of bank orbits gives a cocompact support
for each joined wall under its stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

noncomputable section

variable {G V W J : Type} [Group G] [MulAction G V] [MulAction G W] [MulAction G J]

theorem joined_wall_support_has_orbit_bank
    (join : W→J) (joinMove : ∀ (g : G) w,join (g • w)=g • join w)
    (support : W→Set V)
    (supportMove : ∀ (g : G) w x,x∈support w → g • x∈support (g • w))
    (walls : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set W))
    (banks : ∀ w,HasOrbitBank (MulAction.stabilizer G w) (support w))
    (j : J) : HasOrbitBank (MulAction.stabilizer G j)
      {x : V | ∃ w,join w=j ∧ x∈support w} := by
  let K := MulAction.stabilizer G j
  obtain ⟨I,finite,w,where_⟩ := equivariant_fiber_orbit_bank walls join joinMove j
  let _ : Finite I := finite
  have indexed (i : I) : join (w i)=j := by
    change w i∈{x | join x=j}
    rw [←where_]
    exact ⟨i,1,one_smul _ _⟩
  have aux (i : I) := banks (w i)
  choose L finiteL u read using aux
  let _ (i : I) : Finite (L i) := finiteL i
  let root (t : Σ i,L i) := u t.1 t.2
  refine ⟨(i : I)×L i,inferInstance,root,?_⟩
  ext x
  constructor
  · rintro ⟨⟨i,k⟩,g,rfl⟩
    have coord : u i k∈support (w i) :=
      read i ▸ (show u i k∈orbitBank _ (u i) from ⟨k,1,one_smul _ _⟩)
    exact ⟨g.val • w i,(joinMove g.val _).trans (indexed i ▸ g.property),supportMove g.val _ _ coord⟩
  · rintro ⟨w',reads,here⟩
    have indexed' : w'∈orbitBank K w := where_.symm ▸ (show w'∈{v | join v=j} from reads)
    obtain ⟨i,g,rfl⟩ := indexed'
    have back : g.val⁻¹ • x∈support (w i) := by
      have kept := supportMove g.val⁻¹ (g.val • w i) x here
      rwa [inv_smul_smul] at kept
    obtain ⟨k,h,eq⟩ := (read i).symm ▸ back
    have inK : h.val∈K := by
      change h.val • j=j
      rw [←indexed i,←joinMove]
      exact congrArg join h.property
    refine ⟨⟨i,k⟩,g*⟨h.val,inK⟩,?_⟩
    change (g.val*h.val) • u i k=x
    rw [mul_smul,eq,smul_inv_smul]

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.joined_wall_support_has_orbit_bank
