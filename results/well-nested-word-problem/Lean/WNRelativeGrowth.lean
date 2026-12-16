import WNPolynomialTorsion

/-! A polynomial bound on the ambient balls of a finitely generated
subgroup implies polynomial intrinsic growth, with explicit rescaling
of the generators. This supplies the group-theoretic part of §2. -/
namespace WNPlane
open PolynomialGrowth
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] projectInstance

def RelativePolynomial {X : Type} [Group X] (S : Set X) (H : Subgroup X) : Prop :=
  ∃ C d : Nat, ∀ r : Nat, (cayleyBall S r ∩ (H : Set X)).ncard ≤ C*(r+1)^d

private theorem ball_coe {X : Type} [Group X] (H : Subgroup X) (T : Set H) (r : Nat) {x : H}
    (h : x∈cayleyBall T r) : (x:X) ∈ cayleyBall (H.subtype '' T) r := by
  obtain ⟨l,len,gens,rfl⟩ := h
  refine ⟨l.map H.subtype,by simpa using len,?_,(map_list_prod H.subtype l).symm⟩
  intro t ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  rcases gens b hb with inT|invT
  · exact Or.inl (Set.mem_image_of_mem H.subtype inT)
  · exact Or.inr (Set.mem_image_of_mem H.subtype invT)

theorem polynomial_of_relative {X : Type} [Group X] {S : Set X} (finite : S.Finite)
    (gen : Subgroup.closure S=⊤) (H : Subgroup X) [Group.FG H] (relative : RelativePolynomial S H) :
    HasPolynomialGrowth H := by
  classical
  obtain ⟨T,gens⟩ := Group.fg_def.mp (inferInstance : Group.FG H)
  obtain ⟨k,hk,inc⟩ := OMA.exists_radius gen (T.finite_toSet.image H.subtype)
  obtain ⟨C,d,bound⟩ := relative
  let C' := (C+1)*(k+1)^d
  refine ⟨(T : Set H),T.finite_toSet,gens,(C' : ℝ),d,by dsimp [C']; positivity,fun r hr => ?_⟩
  have compare : growthFunction (T : Set H) r ≤ (cayleyBall S (k*r) ∩ (H:Set X)).ncard := by
    exact Set.ncard_le_ncard_of_injOn H.subtype
      (fun x hx => ⟨OMA.compare_balls inc r (ball_coe H _ r hx),x.property⟩)
      Subtype.val_injective.injOn ((finite_cayleyBall finite _).inter_of_left _)
  have scale : k*r+1≤(k+1)*r := by rw [Nat.add_mul,Nat.one_mul]; omega
  have major := Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_left scale d)
  have answer := compare.trans ((bound (k*r)).trans major)
  rw [Nat.mul_pow,←Nat.mul_assoc] at answer
  exact_mod_cast answer

theorem finite_of_relative_torsion {X : Type} [Group X] {S : Set X} (finite : S.Finite)
    (gen : Subgroup.closure S=⊤) (H : Subgroup X) [Group.FG H] (relative : RelativePolynomial S H)
    (torsion : IsMulTorsion H) : Finite H :=
  finite_of_polynomial_torsion (polynomial_of_relative finite gen H relative) torsion

theorem virtually_cyclic_of_relative {X T : Type} [Group X] {ev : T→X} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) {S : Set X} (finite : S.Finite)
    (gen : Subgroup.closure S=⊤) (H : Subgroup X) [Group.FG H] (relative : RelativePolynomial S H) :
    Group.IsVirtuallyCyclic H := by
  apply virtually_nilpotent_vc_of_no_plane H ((PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent H).mp (polynomial_of_relative finite gen H relative))
  rintro ⟨p⟩
  exact no_plane m wp ⟨⟨fun z => (p.toFun z : X),Subtype.val_injective.comp p.injective,
    congrArg Subtype.val p.zero,fun u v => congrArg Subtype.val (p.add u v)⟩⟩

#print axioms virtually_cyclic_of_relative
end WNPlane
