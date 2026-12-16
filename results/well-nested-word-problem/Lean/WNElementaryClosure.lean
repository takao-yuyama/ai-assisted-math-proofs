import WNElementaryAmenable

/-! The extension and local-pieces construction agrees with the four
closure operations in Day's definition of elementary amenability. -/
namespace WellNestedWordProblem.ElementaryAmenable
variable {A B Q : Type} [Group A] [Group B] [Group Q]

theorem embedding (e : Elementary B) (f : A→*B) (inj : Function.Injective f) : Elementary A := by
  induction e generalizing A with
  | finite => let _ := Finite.of_injective f inj; exact .finite _
  | abelian =>
    let _ : IsMulCommutative A := .of_comm (fun a b => inj (by simp only [map_mul]; exact isMulCommutative_iff.mp inferInstance (f a) (f b)))
    exact .abelian _
  | @extension X Y _ _ π sur _ _ hk hq =>
    let g := π.comp f
    apply Elementary.extension g.rangeRestrict g.rangeRestrict_surjective
    · let k : g.rangeRestrict.ker→*π.ker :=
        (f.comp g.rangeRestrict.ker.subtype).codRestrict π.ker
          (fun x => congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
      exact hk k (fun x y eq => Subtype.ext (inj (congrArg Subtype.val eq)))
    · exact hq g.range.subtype g.range.subtype_injective
  | localPieces pieces ih =>
    apply Elementary.localPieces
    intro J fg
    let k := f.subgroupMap J
    obtain ⟨S,hS,fin⟩ := (Subgroup.fg_iff J).mp fg
    have mapFG := (Subgroup.fg_iff (J.map f)).mpr ⟨f '' S,by rw [←MonoidHom.map_closure,hS],fin.image f⟩
    exact ih (J.map f) mapFG k (fun x y eq => Subtype.ext (inj (congrArg Subtype.val eq)))

private theorem lift_fg (f : A→*B) (sur : Function.Surjective f) (J : Subgroup B) (fg : J.FG) :
    ∃ K : Subgroup A, K.FG ∧ K.map f=J := by
  classical
  obtain ⟨S,gen,sf⟩ := (Subgroup.fg_iff J).mp fg
  let R := Function.surjInv sur '' S
  have push : f '' R=S := by
    change f '' (Function.surjInv sur '' S)=S
    rw [Set.image_image]
    have eq : (fun x => f (Function.surjInv sur x))=id := funext (Function.rightInverse_surjInv sur)
    rw [eq,Set.image_id]
  refine ⟨Subgroup.closure R,(Subgroup.fg_iff _).mpr ⟨R,rfl,sf.image _⟩,?_⟩
  rw [MonoidHom.map_closure,push,gen]

theorem quotient (e : Elementary A) (f : A→*B) (sur : Function.Surjective f) : Elementary B := by
  classical
  induction e generalizing B with
  | finite => let _ := Finite.of_surjective f sur; exact .finite _
  | abelian =>
    let _ : IsMulCommutative B := .of_comm (fun a b => by
      obtain ⟨x,rfl⟩ := sur a; obtain ⟨y,rfl⟩ := sur b
      rw [←map_mul,←map_mul,isMulCommutative_iff.mp inferInstance x y])
    exact .abelian _
  | @extension X Y _ _ π πsur _ _ hk hq =>
    let L := π.ker.map f
    let _ : L.Normal := (inferInstance : π.ker.Normal).map f sur
    let p := QuotientGroup.mk' L
    have pk : p.ker=L := QuotientGroup.ker_mk' L
    apply Elementary.extension p (QuotientGroup.mk'_surjective L)
    · rw [pk]
      exact hk (f.subgroupMap π.ker) (f.subgroupMap_surjective π.ker)
    · let g := p.comp f
      have inc : π.ker≤g.ker := fun x hx => by
        change f x∈p.ker; rw [pk]; exact ⟨x,hx,rfl⟩
      let lift := π.liftOfSurjective πsur ⟨g,inc⟩
      apply hq lift
      intro z
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective L z
      obtain ⟨x,rfl⟩ := sur b
      exact ⟨π x,π.liftOfRightInverse_comp_apply _ _ _ x⟩
  | localPieces pieces ih =>
    apply Elementary.localPieces
    intro J fg
    obtain ⟨K,kfg,mapEq⟩ := lift_fg f sur J fg
    subst J
    exact ih K kfg (f.subgroupMap K) (f.subgroupMap_surjective K)

theorem directed_union (S : Set (Subgroup A))
    (directed : ∀H∈S,∀K∈S,∃L∈S,H≤L ∧ K≤L)
    (covers : ∀ x : A,∃ H∈S,x∈H) (each : ∀H∈S,Elementary H) : Elementary A := by
  classical
  have finiteCover (xs : Finset A) : ∃ H∈S,(xs : Set A)⊆H := by
    induction xs using Finset.induction_on with
    | empty => obtain ⟨H,mem,_⟩ := covers 1; exact ⟨H,mem,by simp⟩
    | insert x xs fresh ih =>
      obtain ⟨H,hH,hxs⟩ := ih; obtain ⟨K,hK,hx⟩ := covers x
      obtain ⟨L,hL,h,k⟩ := directed H hH K hK
      exact ⟨L,hL,by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl|inside
        · exact k hx
        · exact h (hxs inside)⟩
  apply Elementary.localPieces
  intro J fg
  obtain ⟨xs,gen⟩ := fg
  obtain ⟨H,mem,inside⟩ := finiteCover xs
  have le : J≤H := gen ▸ (Subgroup.closure_le _).mpr inside
  exact embedding (each H mem) (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

#print axioms quotient
#print axioms directed_union
end WellNestedWordProblem.ElementaryAmenable
