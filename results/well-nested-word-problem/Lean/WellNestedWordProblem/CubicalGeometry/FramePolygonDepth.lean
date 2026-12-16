import WellNestedWordProblem.CubicalGeometry.LinkCoordinates
import WellNestedWordProblem.CubicalGeometry.GermCliqueCells

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

def germSystem (disc:Discrete seeds):ActionGraph G where
  V:=Germ seeds
  graph:=germGraph seeds
  action:=germAction disc
  move:=germ_move disc

private theorem relabel_point (c:Finset (Orientation seeds)) (t:G) :
    pointGroup c=(pointGroup (c.image (translateChoice t))).map (MulAut.conj t⁻¹).toMonoidHom := by
  classical
  ext g
  constructor
  · intro h
    refine ⟨MulAut.conj t g,?_,by simp [MulAut.conj_apply,mul_assoc]⟩
    apply mem_pointGroup.mpr
    intro y hy; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    simpa [MulAut.conj_apply,translateChoice_mul,mul_assoc] using congrArg (translateChoice t) (mem_pointGroup.mp h x hx)
  · rintro ⟨z,h,rfl⟩
    apply mem_pointGroup.mpr
    intro y hy
    have fixed:=mem_pointGroup.mp h _ (Finset.mem_image_of_mem (translateChoice t) hy)
    simpa [MulAut.conj_apply,translateChoice_mul,mul_assoc] using congrArg (translateChoice t⁻¹) fixed

private theorem pair_clique (disc:Discrete seeds) {A:ActionGraph G} (t:ActionGraph.Coordinates A (germSystem disc))
    (p q:A.V) (pq:p=q ∨ A.graph.Adj p q) : GermClique (t.word p++t.word q).toFinset := by
  intro x hx y hy diff
  have qp:=pq.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
  rcases List.mem_append.mp (List.mem_toFinset.mp hx) with xp|xq <;>
    rcases List.mem_append.mp (List.mem_toFinset.mp hy) with yp|yq
  · exact t.complete p p (Or.inl rfl) _ xp _ yp diff
  · exact t.complete p q pq _ xp _ yq diff
  · exact t.complete q p qp _ xq _ yp diff
  · exact t.complete q q (Or.inl rfl) _ xq _ yq diff

private theorem word_nonempty {A B:ActionGraph G} (t:ActionGraph.Coordinates A B) (p:A.V) : (t.word p)≠[] :=
  List.length_pos_iff.mp ((t.lengths p).symm ▸ t.positive)

theorem frame_model (disc:Discrete seeds) (L:LocalFamily seeds) {A:ActionGraph G}
    (t:ActionGraph.Coordinates A (germSystem disc)) (p:A.V):
    ∃(j:L.cells) (g:G),MulAction.stabilizer G p=(pointGroup j.val).map (MulAut.conj g).toMonoidHom := by
  classical
  let _:=germAction disc
  let S:=(t.word p).toFinset
  have hc:GermClique S:=by simpa [S] using pair_clique disc t p p (Or.inl rfl)
  have live:S.Nonempty:=by simpa [S] using word_nonempty t p
  obtain ⟨c,good,_,fix⟩:=germ_clique_cell disc S live hc
  obtain ⟨g,mem⟩:=L.cover c good
  refine ⟨⟨_,mem⟩,g⁻¹,?_⟩
  rw [←relabel_point]
  ext h
  rw [MulAction.mem_stabilizer_iff,t.fixed,fix]
  exact ⟨fun yes a h=>yes a (List.mem_toFinset.mp h),fun yes a h=>yes a (List.mem_toFinset.mpr h)⟩

private theorem finite_frames {A B:ActionGraph G} (t:ActionGraph.Coordinates A B) (R:Finset B.V):
    {a:A.V | ∀x∈t.word a,x∈R}.Finite := by
  classical
  let P:={a:A.V | ∀x∈t.word a,x∈R}
  let code (p:P) (i:Fin t.length):R :=
    let j:Fin (t.word p.val).length:=⟨i.val,(t.lengths p.val).symm ▸ i.isLt⟩
    ⟨(t.word p.val).get j,p.property _ (List.get_mem _ j)⟩
  have unique:Function.Injective code:=by
    intro p q eq
    apply Subtype.ext (t.injective ?_)
    apply List.ext_getElem ((t.lengths _).trans (t.lengths _).symm)
    intro j h k
    let i:Fin t.length:=⟨j,t.lengths p.val ▸ h⟩
    exact congrArg Subtype.val (congrFun eq i)
  let _ : Finite P:=Finite.of_injective code unique
  exact Set.toFinite P

theorem frame_edges (disc:Discrete seeds) (L:LocalFamily seeds) {A:ActionGraph G}
    (t:ActionGraph.Coordinates A (germSystem disc)) :
    ∃R:Finset A.V,∀p q,A.graph.Adj p q → ∃g:G,g•p∈R ∧ g•q∈R := by
  classical
  let _:=germAction disc
  obtain ⟨R,cover⟩:=germ_clique_reps disc L
  let finite:=finite_frames t R
  refine ⟨finite.toFinset,?_⟩
  intro p q adj
  let S:=(t.word p++t.word q).toFinset
  have live:S.Nonempty:=by simp [S,word_nonempty t p]
  obtain ⟨g,incl⟩:=cover S live (pair_clique disc t p q (Or.inr adj))
  have records (y:A.V) (contained:∀x∈t.word y,x∈S):g•y∈finite.toFinset := by
    apply finite.mem_toFinset.mpr
    intro x hx
    rw [t.moves] at hx
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
    exact incl z (contained _ hz)
  exact ⟨g,records p (fun x hx=>by simp [S,hx]),records q (fun x hx=>by simp [S,hx])⟩

/-- Polygon lifting works in the links of ordered faces of every fixed
dimension. Each such link is represented by a vertex of an iterated
link graph; its stabilizers are actual cubical pointwise stabilizers. -/
theorem frame_polygon_depth (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (F:Family (fun i:L.cells=>pointGroup i.val)) (k n:ℕ):
    ∃d:ℕ,∀{K:∀i:L.cells,Subgroup (pointGroup i.val)} {bad:∀c:F.configs,Finset (setwise G c.val)}
    (f:Filling F K bad),FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d →
      PolygonsLift ((germSystem disc).level k).graph f.kernel n := by
  let t:=(ActionGraph.Coordinates.base (germSystem disc)).iterate k
  obtain ⟨R,edges⟩:=frame_edges disc L t
  exact polygon_depth m C hyp qc F _ R edges (frame_model disc L t) n

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.frame_polygon_depth
