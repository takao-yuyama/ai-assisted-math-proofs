import WellNestedWordProblem.MalnormalSpecialQuotients.CosetWallFamilies

/-! If extension preserves the edge trace of the wall group,
the edge wall orbit embeds in the vertex wall orbit equivariantly. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open scoped Pointwise
noncomputable section

variable {H G I X Y : Type} [Group H] [Group G] [MulAction H X] [MulAction G Y]
variable (f : H →* G) (A : I → Subgroup H) (B : I → Subgroup G)
variable (trace : ∀ i,(B i).comap f=A i)

include trace in
private theorem maps_coset_rel (i : I) {x y : H} :
    QuotientGroup.leftRel (A i) x y → QuotientGroup.leftRel (B i) (f x) (f y) := by
  intro eq
  have inside : x⁻¹*y∈(B i).comap f := (trace i).symm ▸ QuotientGroup.leftRel_apply.mp eq
  have hit : f (x⁻¹*y)∈B i := inside
  rw [map_mul,map_inv] at hit
  exact QuotientGroup.leftRel_apply.mpr hit

def cosetWallEmbedding : CosetWall A ↪ CosetWall B where
  toFun w := ⟨w.1,Quotient.map f (fun _ _ h=>maps_coset_rel f A B trace w.1 h) w.2⟩
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have indexes : i=j := congrArg Sigma.fst eq
    subst j
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective u
    obtain ⟨h,rfl⟩ := Quotient.mk_surjective v
    have same : (QuotientGroup.mk (f g) : G⧸B i)=QuotientGroup.mk (f h) :=
      eq_of_heq (Sigma.ext_iff.mp eq).2
    have lands : f (g⁻¹*h)∈B i := by rw [map_mul,map_inv]; exact QuotientGroup.eq.mp same
    have old : g⁻¹*h∈A i := trace i ▸ (show g⁻¹*h∈(B i).comap f from lands)
    exact congrArg (Sigma.mk i) (QuotientGroup.eq.mpr old)

theorem coset_wall_embedding_equivariant (h : H) (w : CosetWall A) :
    letI := cosetWallAction A
    letI := cosetWallAction B
    cosetWallEmbedding f A B trace (h • w)=f h • cosetWallEmbedding f A B trace w := by
  obtain ⟨i,q⟩ := w
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective q
  exact congrArg (fun g : G=>(⟨i,QuotientGroup.mk g⟩ : CosetWall B)) (map_mul f h u)

theorem coset_wall_embedding_reads_common_sides
    (source : I→X→Bool) (target : I→Y→Bool)
    (stableX : ∀ i (g : H),g∈A i → ∀ x,source i (g • x)=source i x)
    (stableY : ∀ i (g : G),g∈B i → ∀ y,target i (g • y)=target i y)
    (site : X→Y) (equivariant : ∀ (g : H) x,site (g • x)=f g • site x)
    (agrees : ∀ i x,target i (site x)=source i x) (w : CosetWall A) (x : X) :
    cosetWallSide B target stableY (cosetWallEmbedding f A B trace w) (site x)=
      cosetWallSide A source stableX w x := by
  obtain ⟨i,u⟩ := w
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective u
  change target i ((f g)⁻¹ • site x)=source i (g⁻¹ • x)
  rw [←map_inv,←equivariant,agrees]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.coset_wall_embedding_reads_common_sides
