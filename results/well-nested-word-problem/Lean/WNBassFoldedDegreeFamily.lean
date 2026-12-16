import WNBassFoldedSurfaceCharts
import WNBassMarkedAttachments
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Ribbon
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {G V T L C:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G} (d:Domain a) (v:L→Orbit a)

structure Built (q:Orbit a) where
  Alphabet:Type
  [finite:Fintype Alphabet]
  [dec:DecidableEq Alphabet]
  basis:Fix a (d.point q)≃*FreeGroup Alphabet
  leaf:FoldedLeaf d q basis
attribute [instance] Built.finite Built.dec

variable [Fintype L] [Fintype C] [∀l,Fintype (Ports d (v l))]
variable (P:∀l,Built d (v l))
variable (cir:∀l,Ports d (v l)→C) (marker:C→G) (wgt:∀l,Ports d (v l)→ℕ)
variable (two:∀l,(system (P l).leaf.words).MiddleTwoRegular (P l).leaf.maximum.gluing)
noncomputable abbrev orientation (l:L):= (P l).leaf.orient (two l)
abbrev Piece:=(l:L)×FoldedPieces (P l).leaf.maximum.toRealization (orientation d v P two l)
abbrev Basis (p:Piece d v P two):=FoldedBasis (P p.1).leaf.maximum.toRealization (orientation d v P two p.1) p.2
abbrev Boundaries (p:Piece d v P two):=FoldedRims (P p.1).leaf.maximum.toRealization (orientation d v P two p.1) p.2
noncomputable abbrev periph (p:Piece d v P two):Boundaries d v P two p→Polygon.Word (Basis d v P two p):=
  rimWord (P p.1).leaf.maximum.toRealization (orientation d v P two p.1) p.2
noncomputable abbrev label (p:Piece d v P two):Basis d v P two p→G:=
  labeled (P p.1).leaf.maximum.toRealization (orientation d v P two p.1) (P p.1).leaf.marking.embed p.2
noncomputable abbrev at_ (p:Piece d v P two) (j:Boundaries d v P two p):C:=
  targets (P p.1).leaf.maximum.toRealization (orientation d v P two p.1) (cir p.1) j
noncomputable abbrev deg (p:Piece d v P two) (j:Boundaries d v P two p):ℕ:=
  exponents (P p.1).leaf.maximum.toRealization (orientation d v P two p.1) (wgt p.1) j

variable (att:∀l (j:Ports d (v l)),Ratio.Same ((P l).leaf.marking.embed (value FreeGroup.of ((P l).leaf.words j))) ((marker (cir l j))^(wgt l j)))
include att in
theorem simultaneous_degrees (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (infinite:∀c,MullerSchupp.ParentCosets.InfiniteOrder (marker c)) (pos:∀l j,0<wgt l j):
    ∃K:C→ℕ,(∀c,0<K c) ∧
     (∀(p:Piece d v P two) (j:Boundaries d v P two p),deg d v P wgt two p j∣K (at_ d v P cir two p j) ∧ 3≤K (at_ d v P cir two p j)/deg d v P wgt two p j) ∧
     ∀p:Piece d v P two,∃(N:Subgroup (FreeGroup (Basis d v P two p))) (_:N.Normal) (_:N.FiniteIndex),
       ∀(j:Boundaries d v P two p) (s:FreeGroup (Basis d v P two p)) (k:ℕ),s*(value FreeGroup.of (periph d v P two p j))^k*s⁻¹∈N ↔
            K (at_ d v P cir two p j)/deg d v P wgt two p j∣k:=by
  classical
  let _:=Fintype.ofFinite (Piece d v P two)
  let _ (p:Piece d v P two):=Fintype.ofFinite (Boundaries d v P two p)
  obtain ⟨K,h,divide,cover⟩:=Degree.weighted_charts m wp marker infinite (Basis d v P two) (Boundaries d v P two) (periph d v P two)
    (fun p=>rim_census (P p.1).leaf.maximum.toRealization _ p.2)
    (label d v P two) (fun b=>at_ d v P cir two b.1 b.2) (fun b=>deg d v P wgt two b.1 b.2)
    (fun b=>Nat.mul_pos (pos _ _) (degree_spec (P b.1.1).leaf.maximum.toRealization b.2.val).1)
    (fun b=>attaches_to_circle (P b.1.1).leaf.maximum.toRealization _ _ (cir b.1.1) (wgt b.1.1) marker (att b.1.1) b.2)
  exact ⟨K,h,fun p j=>divide ⟨p,j⟩,cover⟩

#print axioms simultaneous_degrees
end WellNestedWordProblem.BassSerre.CyclicVertex
