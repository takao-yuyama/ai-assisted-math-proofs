import WellNestedWordProblem.RelativeSurfaceMaps.CoreCoordinates
import WellNestedWordProblem.RelativeSurfaceMaps.CoreDoubleVisits
import WellNestedWordProblem.RelativeSurfaceMaps.CoreBranchSeats
import WellNestedWordProblem.RelativeSurfaceMaps.CoreAllEdges
import WellNestedWordProblem.RelativeSurfaceMaps.BoundedCoreSubgroups
import Mathlib.Data.ZMod.Basic
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {X Y B Z I:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)}

theorem basis_card [Finite X] [Finite Y] (f:FreeGroup X≃*FreeGroup Y):Nat.card X=Nat.card Y:=by
  let C:=Multiplicative (ZMod 2)
  let pull:(FreeGroup X→*C)≃(FreeGroup Y→*C):={
    toFun:=fun χ=>χ.comp f.symm.toMonoidHom
    invFun:=fun χ=>χ.comp f.toMonoidHom
    left_inv:=fun χ=>by ext x;simp
    right_inv:=fun χ=>by ext x;simp}
  let re:(X→C)≃(Y→C):=(FreeGroup.lift.trans pull).trans FreeGroup.lift.symm
  have card:=Nat.card_congr re
  have two:Nat.card C=2:=by change Nat.card (ZMod 2)=2;simp
  rw [Nat.card_fun,Nat.card_fun,two] at card
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp card.le) ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp card.ge)

variable [Fintype Z] [Fintype I] [Finite B] [Fintype Y] [DecidableEq Y] [Nontrivial Y]
variable (R:Roots H Z I)
private theorem freq (s:FreeGroup B) (i:I):Function.Periodic ((atBase R s).elevations.line i).step (R.commonLength:ℤ):=by
  have divides:(R.word (R.root i)).length∣R.commonLength:=Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  obtain ⟨k,eq⟩:=divides
  have period:=Cyclic.period (newWord R s i) ((atBase R s).positive i)
  rw [new_length] at period
  rw [eq,Nat.cast_mul,mul_comm]
  exact period.nat_mul k

/-- Uniform in the indices of the peripheral subgroups, changes of
basepoint, and the conjugators attaching the edges to the vertex. -/
theorem bounded_core (fg:H.FG) (live:H≠⊥) (u:H≃*FreeGroup Y)
    (irr:¬HasFreeSplitting (fun i=>(u (R.shift i)).toWord)):
    ∃M:CoreModel H,Nat.card M.V≤2*Nat.card Y*Nat.card {g:FreeGroup B // FreeGroup.norm g≤R.commonLength}:=by
  classical
  obtain ⟨M,leafless⟩:=CoreModel.exists_leafless fg live
  let _:=Fintype.ofFinite M.V
  let _:=Fintype.ofFinite M.E
  let a:=atBase R M.offset
  let S:=Model.seats M
  obtain ⟨T⟩:Nonempty (Tracks a S):=traces_exist R M.offset S M.tree.tree.root M.base_site (fun i=>M.lifts (by
    change M.offset*(M.offset⁻¹*(R.shift i:FreeGroup B)*M.offset)*M.offset⁻¹∈H
    simpa [mul_assoc] using (R.shift i).property))
  have rank:Nat.card (NonTree M.tree)=Nat.card Y:=basis_card ((Model.basis M M.tree rfl).trans u)
  have many:2≤Nat.card (NonTree M.tree):=by rw [rank,Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  have two (v:M.V):a.DoubleVisit (S.site v):=by
    let _ :Nonempty (Germ M.src M.dst v):=Finite.card_pos_iff.mp (by have:=leafless v;change 2≤Nat.card (Germ M.src M.dst v) at this;omega)
    let d:=Classical.choice (inferInstance:Nonempty (Germ M.src M.dst v))
    rw [←d.property]
    apply T.double_at
    exact all_twice_at M.tree many leafless T.paths T.start T.loop (fun t root=>Model.transfer M a T u irr t root) d.val.1
  let branch (j:{v:M.V // 3≤degree M.src M.dst v}):=S.site j.val
  have contains (x:FreeGroup B) (b:a.elevations.Branch x):∃j,branch j=WellNestedWordProblem.GraphPair.Whitehead.Sheets.atSheet H x:=by
    obtain ⟨v,three,eq⟩:=T.branch_seat x b
    exact ⟨⟨v,three⟩,eq⟩
  have bound:=a.volume_with R.commonLength R.length_pos (freq R M.offset) S.site S.inj branch two contains
  have max_:=branches_bound M.tree leafless
  rw [rank] at max_
  exact ⟨M,bound.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem bounded_generators (fg:H.FG) (live:H≠⊥) (u:H≃*FreeGroup Y)
    (irr:¬HasFreeSplitting (fun i=>(u (R.shift i)).toWord)):
    ∃(s:FreeGroup B)(F:Finset (FreeGroup B)),(∀g∈F,FreeGroup.norm g+1≤4*Nat.card Y*Nat.card {x:FreeGroup B // FreeGroup.norm x≤R.commonLength}) ∧
      (Subgroup.closure (F:Set (FreeGroup B))).map (MulAut.conj s).toMonoidHom=H:=by
  obtain ⟨M,upper⟩:=bounded_core R fg live u irr
  obtain ⟨F,small,spans⟩:=Refinement.small_generators M.tree M.label _ upper
  refine ⟨M.offset,F,fun g hg=>?_,?_⟩
  · exact (small g hg).trans (by ring_nf;exact le_rfl)
  · rw [spans];exact M.image
#print axioms bounded_generators
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
