import WellNestedWordProblem.MalnormalSpecialQuotients.AmbientLocalWallChart
import WellNestedWordProblem.MalnormalSpecialQuotients.InducedRepresentativePorts
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteTreePortCharts

/-! Vertex charts may be constructed at any chosen representatives.
The same transporter changes both the chart and its boundary maps. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V H W S : Type} [GroupLaw G] [MulAction G V] [Group H] [MulAction H W] [MulAction H S]
variable {ev : T → G} (m : Marking ev)
variable (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (r : Orbit G V → V) (atOrbit : ∀ i, vertexClass G (r i)=i)
variable (P : ∀ i, AmbientLocalWallChart m (MulAction.stabilizer G (r i)))

include atOrbit in
private theorem representative_shift_exists (i : Orbit G V) : ∃ g : G, g • r i = i.out := by
  have eq : vertexClass G i.out=vertexClass G (r i) := (Quotient.out_eq i).trans (atOrbit i).symm
  exact Quotient.exact eq

def representativeShift (i : Orbit G V) : G := (representative_shift_exists r atOrbit i).choose

theorem representative_shift_reads (i : Orbit G V) : representativeShift r atOrbit i • r i = i.out :=
  (representative_shift_exists r atOrbit i).choose_spec

def shiftTwistedChart (i : Orbit G V) : AmbientLocalWallChart m (MulAction.stabilizer G i.out) :=
  (P i).conjugatedTo m C hyp (representativeShift r atOrbit i)
    (stabilizerConjugation _ (representative_shift_reads r atOrbit i))
    (stabilizer_conjugation_reads _ _)

structure SingleRepresentativePort (a : V) (P : AmbientLocalWallChart m (MulAction.stabilizer G a))
    (sign : W → S → Bool) (source : H →* G) (v : V) where
  mover : G
  position : mover • a=v
  subgroupMap : H →* MulAction.stabilizer G a
  action_match : ∀ h : H, mover * (subgroupMap h).val=source h * mover
  wall : W ↪ P.W
  site : S → P.U
  wall_moves : letI := P.wallAction
    ∀ h : H, ∀ w, wall (h • w)=subgroupMap h • wall w
  site_moves : letI := P.siteAction
    ∀ h : H, ∀ x, site (h • x)=subgroupMap h • site x
  reads : ∀ w x, P.side (wall w) (site x)=sign w x
  constant : ∀ w ∉ Set.range wall, ∀ x y, P.side w (site x)=P.side w (site y)

variable (sign : W → S → Bool)

variable {m} in
abbrev NativeRepresentativePort (i : Orbit G V) (source : H →* G) (v : V) :=
  SingleRepresentativePort m (r i) (P i) sign source v

variable {m r P sign} {i : Orbit G V} {source : H →* G} {v : V}

def NativeRepresentativePort.atQuotientRepresentative (A : NativeRepresentativePort r P sign i source v) :
    let K := shiftTwistedChart m C hyp r atOrbit P
    letI := fun j => (K j).wallAction
    letI := fun j => (K j).siteAction
    RepresentativePort (fun j=>(K j).side) sign source v := by
  let K := shiftTwistedChart m C hyp r atOrbit P
  let _ (j : Orbit G V) : MulAction (MulAction.stabilizer G j.out) (K j).W := (K j).wallAction
  let _ (j : Orbit G V) : MulAction (MulAction.stabilizer G j.out) (K j).U := (K j).siteAction
  let g := representativeShift r atOrbit i
  have move : g • r i=i.out := representative_shift_reads r atOrbit i
  let e := stabilizerConjugation g move
  refine {
    index := i
    mover := A.mover*g⁻¹
    position := ?_
    subgroupMap := e.toMonoidHom.comp A.subgroupMap
    action_match := ?_
    wall := A.wall
    site := A.site
    wall_move := ?_
    site_move := ?_
    reads := A.reads
    constant := A.constant }
  · rw [mul_smul,←move,inv_smul_smul]
    exact A.position
  · intro h
    change (A.mover*g⁻¹)*(e (A.subgroupMap h)).val = source h*(A.mover*g⁻¹)
    rw [stabilizer_conjugation_reads, MulAut.conj_apply]
    calc
      _ = (A.mover*(A.subgroupMap h).val)*g⁻¹ := by group
      _ = _ := by rw [A.action_match,mul_assoc]
  · intro h w
    change A.wall (h • w) = (P i).wallAction.smul (e.symm (e (A.subgroupMap h))) (A.wall w)
    rw [e.symm_apply_apply]
    exact A.wall_moves h w
  · intro h x
    change A.site (h • x) = (P i).siteAction.smul (e.symm (e (A.subgroupMap h))) (A.site x)
    rw [e.symm_apply_apply]
    exact A.site_moves h x

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.NativeRepresentativePort.atQuotientRepresentative
