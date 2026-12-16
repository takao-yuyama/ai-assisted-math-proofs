import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedNativeCutSupport
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexModel

/-! Any marked quasiconvex embedding in a compact special model
supplies the actual subdevelopment needed for a cut extension. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G H L V T U : Type} [GroupLaw G] [GroupLaw H] [Fintype L] [Finite V]
variable {E : L→L→Prop} {ev : T→G} {gen : U→H}
variable (X : Local E V) (o : V) (e : G≃*loops X o)

set_option maxHeartbeats 1100000 in
theorem marked_quasiconvex_embedding_has_native_subdevelopment
    (ir : ∀ a,¬E a a) (m : Marking ev) (C : ℕ) (hyper : Rips.FourPoint (wordDistance m) C)
    (f : H→*G) (inj : Function.Injective f) (Q : ℕ) (qc : IsQuasiconvex m f.range Q) :
    ∃ (P : Peripheral X) (_ : Finite P.W) (p : P.W),P.vertex p=o ∧
      sites P.Y p⊆sites X o ∧
      ∃ (inc : loops P.Y p≤loops X o) (a : H≃*loops P.Y p),
        (Subgroup.inclusion inc).comp a.toMonoidHom=e.toMonoidHom.comp f := by
  obtain ⟨N,hyp,near⟩ := marked_orbits X o e m C hyper
  obtain ⟨B,bound⟩ := near f.range Q qc
  let H₀ := f.range.map (inclusion X o e)
  have sub : H₀≤loops X o := by
    rintro _ ⟨g,_,rfl⟩
    exact (e g).property
  obtain ⟨_,P,fin,p,base,group,dev,_⟩ :=
    Development.superconvex_model_with_development X o ir H₀ sub N B hyp bound
  have loopIncl : loops P.Y p≤loops X o := group.symm ▸ sub
  have siteIncl : sites P.Y p⊆sites X o := by
    rw [dev]
    exact fun _ h=>h.1
  let b : H→*loops P.Y p := (inclusion X o e).comp f |>.codRestrict _ (by
    intro h
    rw [group]
    exact ⟨f h,⟨h,rfl⟩,rfl⟩)
  have bInj : Function.Injective b := by
    intro h j eq
    exact inj (e.injective (Subtype.ext (congrArg (fun u : loops P.Y p=>u.val) eq)))
  have bOnto : Function.Surjective b := by
    intro x
    have belongs : x.val∈H₀ := group ▸ x.property
    obtain ⟨g,⟨h,rfl⟩,read⟩ := belongs
    exact ⟨h,Subtype.ext read⟩
  let a := MulEquiv.ofBijective b ⟨bInj,bOnto⟩
  exact ⟨P,fin,p,base,siteIncl,loopIncl,a,rfl⟩

set_option maxHeartbeats 1700000 in
include e in
theorem quasiconvex_cut_extends_through_marked_embedding
    (ir : ∀ a,¬E a a) (symm : ∀ a b,E a b → E b a)
    (m : Marking ev) (C : ℕ) (hyper : Rips.FourPoint (wordDistance m) C)
    (f : H→*G) (inj : Function.Injective f) (Q : ℕ) (qc : IsQuasiconvex m f.range Q)
    (n : Marking gen) (J : ℕ) (hyp : Rips.FourPoint (wordDistance n) J)
    (K : Subgroup H) (B r : ℕ) (wallQC : IsQuasiconvex n K B)
    (side : H→Bool)
    (constant : ∀ x y,(wordDistance n).d x y≤1 →
      ¬Walls.NearSet (wordDistance n) r x (K : Set H) →
      ¬Walls.NearSet (wordDistance n) r y (K : Set H) → side x=side y)
    (stable : ∀ g∈K,∀ x,side (g*x)=side x) :
    ∃ (A : Subgroup G) (cut : G→Bool), A.comap f=K ∧
      (∀ x,cut (f x)=side x) ∧ (∃ R,IsQuasiconvex m A R) ∧ (∀ g∈A,∀ x,cut (g*x)=cut x) ∧
      ∃ s : ℕ,∀ x y,(wordDistance m).d x y≤1 →
        ¬Walls.NearSet (wordDistance m) s x (A : Set G) →
        ¬Walls.NearSet (wordDistance m) s y (A : Set G) → cut x=cut y := by
  obtain ⟨P,finite,p,_,inc,lp,a,read⟩ :=
    marked_quasiconvex_embedding_has_native_subdevelopment X o e ir m C hyper f inj Q qc
  let _ : Finite P.W := finite
  obtain ⟨S,A,cut,base,inside,cv,bank,sign,apart,keeps,trace⟩ :=
    marked_edge_cut_extends_to_native_development P.Y X p o a ir symm inc lp K n J B r hyp wallQC side constant stable
  let D := A.comap e.toMonoidHom
  let cutG : G→Bool := cut ∘ orbitPoint X o e
  have exactTrace : D.comap f=K := by
    change A.comap (e.toMonoidHom.comp f)=K
    rw [←read]
    exact trace
  have each (x : H) : cutG (f x)=side x := by
    have same : orbitPoint X o e (f x)=⟨(orbitPoint P.Y p a x).val,inc (orbitPoint P.Y p a x).property⟩ := by
      apply Subtype.ext
      exact congrArg (fun b : loops X o=>b.val) (DFunLike.congr_fun read x).symm
    change cut (orbitPoint X o e (f x))=side x
    rw [same]
    exact sign x
  obtain ⟨wall,stableG,near⟩ := marked_cut_near_native_carrier_group X o e m C hyper A base inside cv bank cut apart keeps
  exact ⟨D,cutG,exactTrace,each,wall,stableG,near⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.quasiconvex_cut_extends_through_marked_embedding
