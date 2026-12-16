import WNGeometryFiniteTranslates

namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem fixed_signed_poles_by_powers (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {h : G} (inj : Function.Injective (fun z : ℤ => h ^ z)) {p q : Boundary (wordDistance m) (1 : G)}
    (pos : Shadows m (repr p) (fun n => h ^ n)) (neg : Shadows m (repr q) (fun n => h⁻¹ ^ n))
    (k : ℤ) :
    boundaryAction m C hyp (h ^ k) p = p ∧ boundaryAction m C hyp (h ^ k) q = q := by
  have invInj : Function.Injective (fun z : ℤ => h⁻¹ ^ z) := by intro x y e; exact inj (by simpa using e)
  exact ⟨(fixes_power_iff m C hyp inj pos _).mpr
      ⟨1, by decide, by simpa only [pow_one] using ((Commute.refl h).zpow_left k).eq⟩,
    (fixes_power_iff m C hyp invInj neg _).mpr
      ⟨1, by decide, by simpa only [pow_one] using (((Commute.refl h).zpow_left k).inv_right).eq⟩⟩

/-- A translate unchanged by right multiplication by powers of the
period has finitely many possibilities when its pole pair meets two
disjoint compact subsets of the boundary. -/
theorem finitely_many_periodic_translates_between (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    {A B:Set (Boundary (wordDistance m) (1:G))} (ca:IsCompact A) (cb:IsCompact B) (dis:Disjoint A B)
    {Y : Type} (translate : G → Y) (stable : ∀ (g : G) (k : ℤ), translate (g * h ^ k) = translate g) :
    {y : Y | ∃ g : G, y = translate g ∧
      (((boundaryAction m C hyp g) '' ({p, q} : Set _)) ∩ A).Nonempty ∧
      (((boundaryAction m C hyp g) '' ({p, q} : Set _)) ∩ B).Nonempty}.Finite := by
  classical
  let α:=boundaryAction m C hyp
  let f (v:Schreier.Vertex h):=α (Schreier.normal m h v)⁻¹
  let X:=Boundary (wordDistance m) (1:G)
  let U: Set (Schreier.Vertex h):={v | f v p∈A ∧ f v q∈B}
  let V: Set (Schreier.Vertex h):={v | f v p∈B ∧ f v q∈A}
  have i:U.Finite:=finitely_many_pole_cosets m C hyp inj pos neg ca cb dis
  have j:V.Finite:=finitely_many_pole_cosets m C hyp inj pos neg cb ca dis.symm
  apply ((i.union j).image (fun v => translate (Schreier.normal m h v)⁻¹)).subset
  rintro y ⟨g,rfl,⟨l,⟨s,sp,rfl⟩,la⟩,⟨r,⟨t,tp,rfl⟩,rb⟩⟩
  let v:=Schreier.vertex h g⁻¹
  obtain ⟨k,rel⟩:∃k:Int,g⁻¹=h^k*Schreier.normal m h v := (Schreier.same_coset h _ _).mp (Schreier.normal_coset m h v)
  have eq:g=(Schreier.normal m h v)⁻¹*h^(-k) := by rw [zpow_neg]; simpa using congrArg Inv.inv rel
  have val (x:X) (px:α (h^(-k)) x=x) : α g x=f v x := by rw [eq,map_mul,Homeomorph.mul_apply,px]
  obtain ⟨xp, xq⟩ := fixed_signed_poles_by_powers m C hyp inj pos neg (-k)
  have left := val p xp
  have right := val q xq
  refine ⟨v,?_,?_⟩
  · change v∈U∨v∈V
    change α g s∈A at la; change α g t∈B at rb
    rcases sp with rfl|sp <;> rcases tp with rfl|tp
    · exact False.elim (Set.disjoint_left.mp dis la rb)
    · exact Or.inl ⟨left ▸ la,right ▸ ((show t=q from tp) ▸ rb)⟩
    · exact Or.inr ⟨left ▸ rb,right ▸ ((show s=q from sp) ▸ la)⟩
    · exact False.elim (Set.disjoint_left.mp dis ((show s=q from sp) ▸ la) ((show t=q from tp) ▸ rb))
  · rw [eq, stable]

theorem finitely_many_pole_pairs (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    {A B:Set (Boundary (wordDistance m) (1:G))} (ca:IsCompact A) (cb:IsCompact B) (dis:Disjoint A B) :
    {Z:Set (Boundary (wordDistance m) (1:G)) | (∃g:G,Z=(boundaryAction m C hyp g) '' ({p,q}:Set _)) ∧
      (Z∩A).Nonempty ∧ (Z∩B).Nonempty}.Finite := by
  let α := boundaryAction m C hyp
  let X := Boundary (wordDistance m) (1 : G)
  let P : Set X := {p, q}
  have stable (g : G) (k : ℤ) : α (g * h ^ k) '' P = α g '' P := by
    obtain ⟨fixP, fixQ⟩ := fixed_signed_poles_by_powers m C hyp inj pos neg k
    change α (h ^ k) p = p at fixP
    change α (h ^ k) q = q at fixQ
    rw [map_mul]
    change ((α g : X → X) ∘ (α (h ^ k) : X → X)) '' P = α g '' P
    rw [← Set.image_image]
    simp only [P, Set.image_pair, Function.comp_apply, fixP, fixQ]
  apply (finitely_many_periodic_translates_between m C hyp inj pos neg ca cb dis (fun g => α g '' P) stable).subset
  rintro Z ⟨⟨g, rfl⟩, first, second⟩
  exact ⟨g, rfl, first, second⟩

#print axioms finitely_many_periodic_translates_between
#print axioms finitely_many_pole_pairs
end WellNestedWordProblem.Geometry.RayBoundary
