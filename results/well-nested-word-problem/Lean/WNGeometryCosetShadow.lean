import WNGeometryConeExtension
import WNGeometryCosetEscape

/-! A point far from a quasiconvex coset has a definite Gromov-product
gap from every point of that coset, measured against twice its radius. -/
namespace WellNestedWordProblem.Geometry.Walls.Product
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem shadow_gap (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (P:Nat) (qc:IsQuasiconvex m H P) (g:G) (a:Nat) :
    ∃R:Nat,∀x:G,a≤(wordDistance m).d 1 x → ¬CosetNear m H g R x →
      ∀h∈H,gp m x (g*h) < 2*mag m x-2*a := by
  let O := wordDistance m
  let r := O.d 1 g
  refine ⟨a+3*C+3*r+P,?_⟩
  intro x long miss h hh
  by_contra! high
  obtain ⟨s,s0,sx,sl⟩ := OrdinaryHyperbolicity.geodesic m 1 x
  obtain ⟨b,b0,bc,bl⟩ := OrdinaryHyperbolicity.geodesic m 1 (g*h)
  obtain ⟨e,eg,ec,el⟩ := OrdinaryHyperbolicity.geodesic m g (g*h)
  change s.n=O.d 1 x at sl
  change b.n=O.d 1 (g*h) at bl
  change a≤O.d 1 x at long
  change 2*(O.d 1 x:Int)-2*a ≤ (O.d 1 x:Int)+O.d 1 (g*h)-O.d x (g*h) at high
  let t := s.n-a
  have ts : t≤s.n := Nat.sub_le .. 
  have tri := O.triangle 1 (g*h) x
  rw [O.symm (g*h) x] at tri
  have tb : t≤b.n := by dsimp [t]; omega
  have follows := fellow hyp s b (s0.trans b0.symm) t ts tb (by
    rw [sx,bc]; change 2*t+O.d x (g*h)≤s.n+b.n; dsimp [t]; omega)
  obtain ⟨j,hj,close⟩ := close_arcs C hyp b e r (b0 ▸ eg ▸ le_refl _)
    (by rw [bc,ec,O.refl]; omega) t tb
  have cq := translate m (H:Set G) P qc g
  have egm : e.first∈(g*·) '' (H:Set G) := ⟨1,H.one_mem,by change g*1=e.first; rw [eg,mul_one]⟩
  have ecm : e.last∈(g*·) '' (H:Set G) := ⟨h,hh,ec.symm⟩
  obtain ⟨_,⟨u,hu,rfl⟩,d⟩ := cq e egm ecm j hj
  apply miss
  refine ⟨u,hu,?_⟩
  have short := s.to_last t ts
  rw [sx] at short
  have one := O.triangle x (s.v t) (b.v t)
  rw [O.symm x (s.v t)] at one
  have two := O.triangle x (b.v t) (e.v j)
  have three := O.triangle x (e.v j) (g*u)
  change O.d (s.v t) x=s.n-t at short
  change O.d (s.v t) (b.v t)≤2*C at follows
  change O.d (b.v t) (e.v j)≤3*r+C at close
  change O.d (e.v j) (g*u)≤P at d
  change O.d x (g*u)≤a+3*C+3*r+P
  have short' : O.d (s.v t) x≤a := by rw [short]; dsimp [t]; omega
  omega

/-- Bounded perturbations far along a cone cost only one hyperbolicity
constant in the previously obtained product lower bound. -/
theorem perturb (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (x y z:G) (K L:Nat) (old:2*mag m x-K≤gp m x y) (long:
      (wordDistance m).d 1 x+L≤(wordDistance m).d 1 y) (near:(wordDistance m).d y z≤L) :
    2*mag m x-K-C≤gp m x z := by
  let O := wordDistance m
  have endp := O.triangle 1 z y
  rw [O.symm z y] at endp
  have nex : 2*mag m x≤gp m y z := by
    change 2*(O.d 1 x:Int)≤(O.d 1 y:Int)+O.d 1 z-O.d y z
    change O.d 1 x+L≤O.d 1 y at long; change O.d y z≤L at near; omega
  have h := four m C hyp x y z
  omega

#print axioms shadow_gap
end WellNestedWordProblem.Geometry.Walls.Product
