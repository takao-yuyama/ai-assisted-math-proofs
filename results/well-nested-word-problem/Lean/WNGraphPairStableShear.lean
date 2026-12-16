import WNGraphPairPeripheralHNN
namespace WellNestedWordProblem.GraphPair.StableShear
open Monoid WellNestedWordProblem.GraphPair.PeripheralHNN
variable {A:Type} [Group A]

def shear (a:A) : Whole A→*Whole A := Coprod.lift Coprod.inl (zpowersHom _ (stable A*Coprod.inl a))

@[simp] theorem on_base (a b:A) : shear a (Coprod.inl b)=Coprod.inl b := by simp [shear]
@[simp] theorem on_stable (a:A) : shear a (stable A)=stable A*Coprod.inl a := by simp [shear,stable,zpowersHom]

private theorem cancel (a b:A) (ab:a*b=1) : (shear a).comp (shear b)=MonoidHom.id _ := by
  apply Coprod.hom_ext
  · exact MonoidHom.ext (fun x=>by change shear a (shear b (Coprod.inl x))=Coprod.inl x; simp)
  · apply MonoidHom.ext_mint
    change shear a (shear b (stable A))=stable A
    rw [on_stable,map_mul,on_stable,on_base,mul_assoc,←map_mul,ab,map_one,mul_one]

def changeBasis (a:A) : Whole A≃*Whole A :=
  (shear a).toMulEquiv (shear a⁻¹) (cancel a⁻¹ a (inv_mul_cancel a)) (cancel a a⁻¹ (mul_inv_cancel a))

theorem once (a b:A) : changeBasis a⁻¹ (stable A*Coprod.inl b)=stable A*Coprod.inl (a⁻¹*b) := by
  change shear a⁻¹ (stable A*Coprod.inl b)=stable A*Coprod.inl (a⁻¹*b)
  rw [map_mul,on_stable,on_base,map_mul,mul_assoc]

theorem twice (a b:A) : changeBasis a⁻¹ (stable A*Coprod.inl a*stable A*Coprod.inl b)=
    (stable A)^2*Coprod.inl (a⁻¹*b) := by
  rw [map_mul,map_mul,once]
  change _*shear a⁻¹ (stable A)*shear a⁻¹ (Coprod.inl b)=_
  simp [pow_two,mul_assoc]

abbrev unit : Multiplicative Int := Multiplicative.ofAdd 1

theorem square_proper : Subgroup.zpowers (unit^2)≠⊤ := by
  intro eq
  have hit:unit∈Subgroup.zpowers (unit^2) := eq ▸ Subgroup.mem_top _
  obtain ⟨n,hn⟩:=hit
  have two:=congrArg Multiplicative.toAdd hn
  change n • (2:Int)=(1:Int) at two
  simp only [zsmul_eq_mul] at two
  omega

/-- The opposite-sign case is carried by the HNN base. In the
same-sign case the regrouped base has the proper index-two edge
subgroup of the stable cyclic free factor. -/
theorem same_sign_carried (a b:A) :
    let C:=Subgroup.zpowers (unit^2)
    let φ:Whole A≃*PeripheralAmalgam.Amalgam C A :=
      ((changeBasis a⁻¹).trans (MulEquiv.coprodComm A (Multiplicative Int))).trans (PeripheralAmalgam.regroup C A)
    φ (stable A*Coprod.inl a*stable A*Coprod.inl b)∈
      (PushoutI.of (φ:=PeripheralAmalgam.attach C A) false).range := by
  let C:=Subgroup.zpowers (unit^2)
  let c:C:=⟨unit^2,Subgroup.mem_zpowers _⟩
  refine ⟨Coprod.inl c*Coprod.inr (a⁻¹*b),?_⟩
  change (PushoutI.of (φ:=PeripheralAmalgam.attach C A) false) (Coprod.inl c*Coprod.inr (a⁻¹*b))=PeripheralAmalgam.fromFree C A (Coprod.swap A (Multiplicative Int) (changeBasis a⁻¹ (stable A*Coprod.inl a*stable A*Coprod.inl b)))
  have image : Coprod.swap A (Multiplicative Int) (changeBasis a⁻¹ (stable A*Coprod.inl a*stable A*Coprod.inl b))=Coprod.inl (unit^2)*Coprod.inr (a⁻¹*b) := by
    rw [twice]; simp [stable,unit]
  rw [image,map_mul (PeripheralAmalgam.fromFree C A),
    map_mul (PushoutI.of (φ:=PeripheralAmalgam.attach C A) false) (Coprod.inl c) (Coprod.inr (a⁻¹*b))]
  simp only [PeripheralAmalgam.fromFree,Coprod.lift_apply_inl,Coprod.lift_apply_inr,MonoidHom.comp_apply]
  exact congrArg (fun z=>z*_) (PeripheralAmalgam.on_peripheral C A c).symm

end WellNestedWordProblem.GraphPair.StableShear
#print axioms WellNestedWordProblem.GraphPair.StableShear.same_sign_carried
