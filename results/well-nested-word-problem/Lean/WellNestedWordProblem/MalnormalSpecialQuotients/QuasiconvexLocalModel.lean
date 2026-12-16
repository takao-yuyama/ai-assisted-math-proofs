import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexModel
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! Quasiconvex subgroups of hyperbolic compact-special groups
have finite special models and are separable. The modeller uses
the actual full development of the given compact model and also
supplies its superconvex peripheral immersion. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G L V T:Type} [GroupLaw G] [Fintype L] [Finite V] {E:L→L→Prop} {ev:T→G}

theorem local_peripherals (m:Marking ev) (X:Local E V) (o:V) (e:G≃*loops X o) (ir:∀a,¬E a a)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C):
    ∃J:Nat,Rips.FourPoint (metric X o) J ∧ ∀(H:Subgroup G) (Q:Nat),IsQuasiconvex m H Q→
      let φ:=inclusion X o e
      ∃R:Nat,ContainsLines (metric X o) (inside X o (H.map φ) R) ∧
      ∃P:Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=o ∧ loops P.Y p=H.map φ ∧
        ∃q:carrier X o (H.map φ) R→P.W,Function.Surjective q ∧
          (∀u,P.vertex (q u)=proj X o ⟨u.val,u.property.1⟩) ∧
          ∀u v,q u=q v ↔ ∃h:H.map φ,h.val*v.val=u.val:=by
  obtain ⟨J,hyper,near⟩:=marked_orbits X o e m C hyp
  refine ⟨J,hyper,?_⟩
  intro H Q qc
  obtain ⟨N,good⟩:=near H Q qc
  have sub:H.map (inclusion X o e)≤loops X o:=by
    rintro _ ⟨g,_,rfl⟩;exact (e g).property
  exact ⟨N+4*J,superconvex_model X o ir _ sub J N hyper good⟩

theorem separable_pullback {A B:Type} [Group A] [Group B] (f:A→*B) (inj:Function.Injective f)
    (H:Subgroup A) (closed:Separates (H.map f)):Separates H:=by
  intro g out
  have miss:f g∉H.map f:=by rintro ⟨h,hh,eq⟩;exact out (inj eq ▸ hh)
  obtain ⟨K,idx,within,outside⟩:=closed (f g) miss
  exact ⟨K.comap f,inferInstanceAs (K.comap f).FiniteIndex,fun _ h=>within ⟨_,h,rfl⟩,outside⟩

theorem quasiconvex_special_subgroup (m:Marking ev) (model:FiniteSpecialModel G) (C Q:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (H:Subgroup G) (qc:IsQuasiconvex m H Q):
    FiniteSpecialModel H ∧ Separates H:=by
  classical
  obtain ⟨A,U,finA,finU,F,sy,ir,X,o,⟨e⟩⟩:=model
  letI:=Fintype.ofFinite A
  obtain ⟨J,hyper,all⟩:=local_peripherals m X o e ir C hyp
  obtain ⟨R,lines,P,finP,p,base,img,q,surj,over_,fibres⟩:=all H Q qc
  let σ:=inclusion X o e
  have inj:Function.Injective σ:=Subtype.val_injective.comp e.injective
  let f:=σ.comp H.subtype
  have range_eq:f.range=H.map σ:=by
    ext b
    constructor <;>rintro ⟨u,hu⟩
    · exact ⟨u.val,u.property,hu⟩
    · obtain ⟨hu,eq⟩:=hu;exact ⟨⟨u,hu⟩,eq⟩
  have iso:H≃*loops P.Y p:=(MonoidHom.ofInjective (f:=f) (inj.comp Subtype.val_injective)).trans
    (MulEquiv.subgroupCongr (range_eq.trans img.symm))
  exact ⟨⟨A,P.W,finA,finP,F,sy,ir,P.Y,p,⟨iso⟩⟩,
    separable_pullback σ inj H (img ▸ local_loops_separable P.Y p)⟩

#print axioms local_peripherals
#print axioms quasiconvex_special_subgroup
end
end WellNestedWordProblem.MalnormalSpecialQuotients
