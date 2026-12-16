import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitalSuperconvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralCarrier

/-! Given the labelled development over a cubical base, the
superconvex peripheral model is a finite, specified local
map to that base and realizes the prescribed subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T L U:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)} {E:L→L→Prop}

theorem superconvex_peripheral (m:Marking ev) (H:Subgroup G) (o:V seeds) (C Q:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (qc:IsQuasiconvex m H Q)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (F:Finset (V seeds)) (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite)
    (lab:Labeled seeds E) (X:Local E U)
    (mv:∀a,∀h:H,∀{x y},lab.lab.edge a x y→lab.lab.edge a (translateChoice h.val x) (translateChoice h.val y))
    (π:V seeds→U) (same:∀h:H,∀v,π (translateChoice h.val v)=π v)
    (edgesOver:∀a,∀{x y},lab.lab.edge a x y→X.edge a (π x) (π y))
    (f:H→*Artin E) (dev:V seeds→Artin E) (base:dev o=1)
    (step:∀a,∀{x y},lab.lab.edge a x y→dev y=dev x*gen E a) (vals:∀h:H,dev (translateChoice h.val o)=f h):
    ∃R:Nat,Superconvex.ContainsLines (regionDistance o) (hullRegion H o R) ∧
      ∃P:DoubleDot.Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=π o ∧ loops P.Y p=f.range ∧
        ∃q:Interior (chunk H o R) o→P.W,Function.Surjective q ∧ (∀u,P.vertex (q u)=π u.val) ∧
          ∀u v,q u=q v ↔ ∃h:H,translateChoice h.val v.val=u.val:=by
  obtain ⟨R,lines,A,reps⟩:=orbital_superconvex m H o C Q hyp qc conn F cocompact proper fixed
  refine ⟨R,lines,?_⟩
  exact descend H o (chunk H o R) (fun h=>conn h.val) (chunk_invariant H o R) lab X
    (into_thick (orbit H o) R ⟨1,translateChoice_one o⟩) A (fun v walk inside=>reps ⟨v,walk⟩ inside)
    mv π same edgesOver f dev base step vals

#print axioms superconvex_peripheral
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

