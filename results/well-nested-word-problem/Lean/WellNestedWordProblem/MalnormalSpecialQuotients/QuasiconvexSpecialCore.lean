import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalCore
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitInterval
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitEstimates
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! Quasiconvex subgroups in a proper cocompact labelled wall dual
inherit a finite Salvetti local model. Local finiteness follows from
the partial bijection in each of the finitely many colours. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
variable {G T L:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)} {E:L→L→Prop}

theorem finite_balls [Finite L] (T:Labeled seeds E) (o:V seeds) (r:Nat) : (ball o r).Finite := by
  classical
  have near (x:V seeds) : {y | (dualGraph seeds).Adj x y}.Finite := by
    let S (a:L):Set (V seeds):={y|T.lab.edge a x y}
    let U (a:L):Set (V seeds):={y|T.lab.edge a y x}
    have one (a:L) : (S a).Subsingleton:=fun _ h _ k=>(T.lab.injective_edges a).next h k
    have two (a:L) : (U a).Subsingleton:=fun _ h _ k=>(T.lab.injective_edges a).prev h k
    apply (Set.finite_iUnion (fun a:L=>(one a).finite.union (two a).finite)).subset
    intro y adj
    obtain ⟨a,e⟩:=(T.covers x y).mp adj
    exact Set.mem_iUnion.mpr ⟨a,e⟩
  apply (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_ball (dualGraph seeds) near o r).subset
  rintro v ⟨reach,dist⟩
  obtain ⟨p,len⟩:=reach.exists_walk_length_eq_dist
  exact ⟨p,len.le.trans dist⟩

theorem special_subgroup [Finite L] (m:Marking ev) (H:Subgroup G) (lab:Labeled seeds E)
    (symm:∀a b,E a b → E b a) (irrefl:∀a,¬E a a)
    (o:V seeds) (F:Finset (V seeds)) (C Q:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (qc:IsQuasiconvex m H Q)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (fixed:{g:G|translateChoice g o=o}.Finite)
    (mv:∀a,∀h:H,∀{x y},lab.lab.edge a x y→lab.lab.edge a (translateChoice h.val x) (translateChoice h.val y))
    (f:H→*Artin E) (inj:Function.Injective f) (dev:V seeds→Artin E) (base:dev o=1)
    (step:∀a,∀{x y},lab.lab.edge a x y→dev y=dev x*gen E a)
    (at_orbit:∀h:H,dev (translateChoice h.val o)=f h) : FiniteSpecialModel H ∧ Separates f.range := by
  obtain ⟨A,dense⟩:=orbit_dense o conn F cocompact
  obtain ⟨L',lip⟩:=orbit_lipschitz m o conn
  obtain ⟨B,bound⟩:=orbit_proper m o conn (finite_balls lab o) fixed (2*A+1)
  obtain ⟨D,interval⟩:=orbit_interval_close m H o C Q A L' B hyp qc conn dense lip bound
  obtain ⟨W,fin,X,w,eq⟩:=local_core lab H o D interval (fun h=>conn h.val) (finite_balls lab o) mv f dev base step at_orbit
  exact ⟨⟨L,W,inferInstance,fin,E,symm,irrefl,X,w,⟨(MonoidHom.ofInjective (f:=f) inj).trans (MulEquiv.subgroupCongr eq.symm)⟩⟩,
    eq ▸ local_loops_separable X w⟩

#print axioms special_subgroup
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

