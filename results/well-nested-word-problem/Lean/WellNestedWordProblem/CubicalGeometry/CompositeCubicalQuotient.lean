import WellNestedWordProblem.CubicalGeometry.FinitePeripheralQuotients
import WellNestedWordProblem.CubicalGeometry.CyclicPeripheralQuotients
import WellNestedWordProblem.CubicalGeometry.ProductsFromFiniteTests
import WellNestedWordProblem.CubicalGeometry.TorsionPatternTests
import WellNestedWordProblem.CubicalGeometry.CompositeLinkControl
import WellNestedWordProblem.CubicalGeometry.CompositeOrbitLoops
import WellNestedWordProblem.CubicalGeometry.FiniteCellImages
import WellNestedWordProblem.CubicalGeometry.GrammarFillings

/-! The complete chain of algebraic fillings can be applied directly
to the original cubes. Thus square loops, embedded original cubes,
full flag links and uniqueness hold together with finite stabilizer
images and a torsion-free kernel in the final quotient. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

def FiniteCubicalQuotient (disc:Discrete seeds) (s:Finset G):Prop:=
  ∃(A:Type) (gr:GroupLaw A),letI:=gr
    ∃π:G→*A,Function.Surjective π ∧
    (∃(B:Type) (e:B→A) (v:Marking e) (δ:Nat),Rips.FourPoint (wordDistance v) δ) ∧
    (∀c:Finset (Orientation seeds),Good c → Finite ((stabilizer c).map π)) ∧
    Set.InjOn π (s:Set G) ∧ (∀x∈π.ker,IsOfFinOrder x → x=1) ∧
    CubicalOrbitLoops seeds disc π.ker ∧ CellsEmbedded seeds π.ker ∧ OrbitLinkFlag seeds disc π.ker ∧
    ∀k,(germSystem disc).UniqueClique π.ker k

theorem composite_cubical_quotient {P:GroupProperty} (cls:LocalFillingClass P) (m:Marking ev) (C:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (disc:Discrete seeds) (L:LocalFamily seeds)
    (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (good:∀i:L.cells,P (pointGroup i.val) (pointGroup i.val).toGroup) (s:Finset G):FiniteCubicalQuotient disc s:=by
  classical
  let H (i:L.cells):=pointGroup i.val
  obtain ⟨B,links⟩:=flag_control m disc L
  let cat:=boundedWords (alphabet m L.cells B) 9
  obtain ⟨emb,embeds⟩:=embedding_tests L
  obtain ⟨tors,safe⟩:=finite_torsion_tests m C hyp H s
  obtain ⟨A,gr,statement⟩:=finite_peripheral_quotient cls m C hyp H qc good (cat ∪ emb ∪ tors)
  let _:=gr
  obtain ⟨π,sur,hyper,fin,local_,test⟩:=statement
  have inclC (w) (hw:w∈cat):w∈cat ∪ emb ∪ tors:=Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have inclE (w) (hw:w∈emb):w∈cat ∪ emb ∪ tors:=Finset.mem_union_left _ (Finset.mem_union_right _ hw)
  obtain ⟨flag,unique⟩:=links π (lifts_of_catalog m H π 9 B (fun w hw=>test w (inclC w hw)))
  obtain ⟨inj,nt⟩:=safe π (fun w hw=>test w (Finset.mem_union_right _ hw))
  exact ⟨A,gr,π,sur,hyper,finite_cell_images L π fin,inj,nt,local_kernel_loops disc L π local_,
    embeds π (fun w hw=>test w (inclE w hw)),flag,unique⟩

theorem cyclic_cell_quotient (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (vc:∀i:L.cells,Group.IsVirtuallyCyclic (pointGroup i.val)) (s:Finset G):FiniteCubicalQuotient disc s:=
  composite_cubical_quotient cyclic_filling_class m C hyp disc L qc vc s

#print axioms composite_cubical_quotient
#print axioms cyclic_cell_quotient
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
