import WNBassCylinderCoreDegree
import WNBassSimultaneousLeaves
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.Geometry.RayBoundary
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a) (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
local notation "A" => cylinderAction live cyclic m wp
local notation "D" => Cylinders.tree t (direction live)
variable (v:V) (branch:¬Pruning.Terminal (Cylinders.tree t (direction live)) (.inl v))
local notation "C" => coreAction live cyclic m wp v branch
local notation "U" => core live v branch
variable (tf:∀x:G,IsOfFinOrder x→x=1)
include tf in
theorem core_edge {x y:CoreNode live v branch} (e:(U).Adj x y):
    Nonempty (Multiplicative ℤ≃*(Fix C x ⊓ Fix C y:Subgroup G)):=by
  have adj:=(core_adj live v branch x y).mp e
  rw [core_fix,core_fix]
  obtain ⟨w,c,l,r⟩|⟨w,c,l,r⟩:=bipartite t (direction live) adj
  · rw [l,r] at adj ⊢
    exact seam_cyclic live cyclic m wp tf w c ((mixed _ _ ..).mp adj)
  · rw [l,r] at adj ⊢
    rw [inf_comm]
    exact seam_cyclic live cyclic m wp tf w c ((mixed _ _ ..).mp adj.symm)

include tf in
theorem core_edges : CyclicEdges C ∧ LiveRims C:=by
  have any (e:Edge U):∃z:Rim (a:=C) e,z≠1 ∧ ∀w:Rim (a:=C) e,∃n:ℤ,z^n=w:=by
    obtain ⟨f⟩:=core_edge live cyclic m wp v branch tf e.edge
    let z:=f (Multiplicative.ofAdd (1:ℤ))
    refine ⟨z,fun h=>(by decide : Multiplicative.ofAdd (1:ℤ)≠1) (f.injective (h.trans f.map_one.symm)),fun w=>?_⟩
    refine ⟨(f.symm w).toAdd,?_⟩
    change f (Multiplicative.ofAdd (1:ℤ))^_=_
    rw [←map_zpow]
    change f (Multiplicative.ofAdd ((f.symm w).toAdd • (1:Int)))=w
    simp
  exact ⟨fun e=>⟨(any e).choose,(any e).choose_spec.2⟩,fun e=>⟨(any e).choose,(any e).choose_spec.1⟩⟩

variable (d:Domain (coreAction live cyclic m wp v branch))
theorem old_fix {x:CoreNode live v branch} {w:V} (eq:x.val.val=.inl w):Fix C x=Fix a w:=by
  rw [core_fix,eq]
  ext g; exact ⟨fun h=>Sum.inl.inj h,fun h=>congrArg Sum.inl h⟩

include tf in
theorem core_charts (mark:MullerSchupp.CenterGeometry.Marking ev) (end_:OneEnded ev) (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a)
    (free:∀v,IsFreeGroup (Fix a v)) :
    ∃z:∀q:EdgeClass C,Rim (a:=C) (representative d q),(∀(q:EdgeClass C) (w:Rim (a:=C) (representative d q)),∃n:ℤ,z q^n=w) ∧
      ∀(o:Orbit C) (w:V), (d.point o).val.val=.inl w →
       ∃(X:Type) (_:Fintype X) (_:DecidableEq X) (_:Nontrivial X) (basis:Fix C (d.point o)≃*FreeGroup X)
        (W:FoldedLeaf d o basis), W.generator=z:=by
  obtain ⟨all,still⟩:=core_edges live cyclic m wp v branch tf
  obtain ⟨z,span⟩:=rim_generators d all
  refine ⟨z,span,fun o w eq=>?_⟩
  have fx:=old_fix live cyclic m wp v branch eq
  apply shared_marking d o z span mark end_ (core_noflip live cyclic m wp v branch) (core_finite live cyclic m wp v branch vs es).2 all still
  · rw [fx]; exact free w
  · rw [fx]; exact core_nonabelian live m wp v branch eq
#print axioms core_charts
end WellNestedWordProblem.BassSerre.Cylinders
