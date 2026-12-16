import WNGeometryCentralizerSeparation
import WNGeometryStraddlingReps
import WNGeometryPairStabilizer

/-! A finite quotient separates all self-crossings at once. The chosen
finite-index subgroup contains the entire pole-pair stabilizer. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem separate_straddles (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    [Group.ResiduallyFinite G] (tf:∀x:G,IsOfFinOrder x → x=1)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (S:BoundarySides p q) (stable:∀k:Int,∀x,(boundaryAction m C hyp (h^k)) x∈S.left ↔ x∈S.left) :
    ∃J:Subgroup G,J.FiniteIndex ∧ h∈J ∧ boundaryStab (boundaryAction m C hyp) ({p,q}:Set _)≤J ∧
      ∀g∈J,¬Straddles S ((boundaryAction m C hyp g) '' ({p,q}:Set _)) := by
  classical
  let α:=boundaryAction m C hyp; let P:=({p,q}:Set _)
  obtain ⟨ds,away,reduce⟩:=straddling_reps m C hyp inj ne pos neg S stable
  have inverse:Function.Injective (fun z:Int=>h⁻¹^z) := by intro i j e; exact inj (by simpa using e)
  have miss (d:G) (hd:d∈ds) : ¬Commute d h := by
    intro commute; apply away d hd
    have fp:α d p=p := (fixes_power_iff m C hyp inj pos d).mpr ⟨1,by decide,by simpa only [pow_one] using commute.eq⟩
    have fq:α d q=q := (fixes_power_iff m C hyp inverse neg d).mpr ⟨1,by decide,by simpa only [pow_one] using commute.inv_right.eq⟩
    change α d '' ({p,q}:Set _)={p,q}; simp [fp,fq]
  obtain ⟨J,finite,keep,drop⟩:=CentralizerSeparation.avoid h ds miss
  have inJ:boundaryStab α P≤J := fun d hd=>keep d (pole_stabilizer_commutes m C hyp tf inj ne pos neg d hd)
  have hj:h∈J := keep h (Commute.refl h)
  refine ⟨J,finite,hj,inJ,?_⟩
  intro g hg crossing
  obtain ⟨d,hd,k,identify⟩:=reduce g crossing
  let s:=d⁻¹*(h^k*g)
  have stab:s∈boundaryStab α P := by
    change α (d⁻¹*(h^k*g)) '' P=P
    rw [map_mul]
    change (fun w=>α d⁻¹ (α (h^k*g) w)) '' P=P
    rw [←image_image,show α (h^k*g) '' P=α d '' P from identify,map_inv]
    change (α d).symm '' (α d '' P)=P
    rw [(α d).image_symm,(α d).preimage_image]
  apply drop d hd
  have dEq:d=(h^k*g)*s⁻¹ := by dsimp [s]; group
  rw [dEq]; exact J.mul_mem (J.mul_mem (J.zpow_mem hj _) hg) (J.inv_mem (inJ stab))

theorem straddles_of_crossing {X:Type} [TopologicalSpace X] {p q a b:X} (S:BoundarySides p q)
    {x:X} (hx:x∈({p,q}:Set X)ᶜ) (shape:S.left=connectedComponentIn ({p,q}:Set X)ᶜ x)
    (dis:Disjoint ({a,b}:Set X) {p,q}) (both:TwoSides p q a b) : Straddles S {a,b} := by
  let P:=({p,q}:Set X)
  have ay:a∈Pᶜ := Set.disjoint_left.mp dis (by simp)
  have by':b∈Pᶜ := Set.disjoint_left.mp dis (by simp)
  have hit:x∈connectedComponentIn Pᶜ a∪connectedComponentIn Pᶜ b := by change x∈connectedComponentIn ({p,q}:Set X)ᶜ a∪connectedComponentIn ({p,q}:Set X)ᶜ b; rw [both.2]; exact hx
  have belongs (t:X) (ty:t∈Pᶜ) (missing:t∉S.left) : t∈S.right :=
    (show t∈S.left∪S.right from S.cover ▸ ty).resolve_left missing
  rcases hit with l|r
  · have side:S.left=connectedComponentIn Pᶜ a := shape.trans (connectedComponentIn_eq l).symm
    exact ⟨⟨a,by simp,side ▸ mem_connectedComponentIn ay⟩,⟨b,by simp,belongs b by' (side ▸ both.1)⟩⟩
  · have side:S.left=connectedComponentIn Pᶜ b := shape.trans (connectedComponentIn_eq r).symm
    have miss:a∉connectedComponentIn Pᶜ b := fun h=>both.1 (connectedComponentIn_eq h ▸ mem_connectedComponentIn by')
    exact ⟨⟨b,by simp,side ▸ mem_connectedComponentIn by'⟩,⟨a,by simp,belongs a ay (side ▸ miss)⟩⟩

#print axioms separate_straddles
end WellNestedWordProblem.Geometry.RayBoundary
