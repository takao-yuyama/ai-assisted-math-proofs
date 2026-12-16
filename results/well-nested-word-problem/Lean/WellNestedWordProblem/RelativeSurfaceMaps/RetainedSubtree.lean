import WellNestedWordProblem.RelativeSurfaceMaps.ContractionStabilizers
import WellNestedWordProblem.RelativeSurfaceMaps.StrictRefinements

namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision SimpleGraph WellNestedWordProblem.Geometry.TreeSplitting
open WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps
attribute [local instance] WNPlane.projectInstance

variable {V G : Type} [Group G] (t : Rooted V) (contract : Set (Upper t))

def contractedGraph : SimpleGraph V where
  Adj := Contracted t contract
  symm := ⟨fun _ _ ⟨e, h, c⟩ => ⟨e,h.swap,c⟩⟩
  loopless := ⟨by
    intro x h
    obtain ⟨e, ends, _⟩ := h
    have e' : t.Adj e.val (t.parent e.val) := Or.inl ⟨e.property,rfl⟩
    have eq : e.val = t.parent e.val := by
      rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> exact l.trans r.symm
    exact (show (graph t).Adj _ _ from e').ne eq⟩

theorem contracted_subgraph : contractedGraph t contract ≤ graph t := by
  intro x y h
  obtain ⟨e, ends, _⟩ := h
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨e.property,rfl⟩
  · exact Or.inr ⟨e.property,rfl⟩

theorem reachable_contract {x y : V} (h : project t contract x = project t contract y) :
    (contractedGraph t contract).Reachable x y := by
  have c := (project_eq_iff t contract).mp h
  clear h
  induction c with
  | rel x y e => exact (show (contractedGraph t contract).Adj x y from e).reachable
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem second_map {U W : Type} {P : SimpleGraph U} {Q : SimpleGraph W}
    (f : P →g Q) {x y : U} (p : P.Walk x y) : (p.map f).snd = f p.snd := by
  cases p with
  | nil => rfl
  | cons h q => cases q <;> rfl

/-- A connected subtree none of whose edges is contracted embeds in
the quotient. Equality of projected vertices gives a path made of
contracted edges. Uniqueness of tree paths then excludes two vertices
in the same retained subtree. -/
theorem injective_on_subtree (S : Set V) (connected : ((graph t).induce S).Preconnected)
    (retained : ∀ x ∈ S, ∀ y ∈ S, ¬ Contracted t contract x y) :
    Set.InjOn (project t contract) S := by
  classical
  intro x hx y hy same
  by_contra different
  let p := (connected ⟨x,hx⟩ ⟨y,hy⟩).some.toPath
  let q := (reachable_contract t contract same).some.toPath
  let inc : (graph t).induce S →g graph t := ⟨Subtype.val, fun h => h⟩
  let ambient : contractedGraph t contract →g graph t := SimpleGraph.Hom.ofLE (contracted_subgraph t contract)
  have ppath : (p.val.map inc).IsPath :=
    (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr p.property
  have qpath : (q.val.map ambient).IsPath :=
    (Walk.isPath_map_iff_of_injective (fun _ _ h => h)).mpr q.property
  have eq := (is_tree t).isAcyclic.subsingleton_path x y |>.elim
    ⟨p.val.map inc,ppath⟩ ⟨q.val.map ambient,qpath⟩
  have snd := congrArg (fun r : (graph t).Path x y => r.val.snd) eq
  have qEdge : Contracted t contract x q.val.snd := q.val.adj_snd (Walk.not_nil_of_ne different)
  simp only [second_map] at snd
  change p.val.snd.val = q.val.snd at snd
  exact retained x hx p.val.snd.val p.val.snd.property (snd.symm ▸ qEdge)

theorem retained_edge_map (x y : V) (edge : t.Adj x y) (stay : ¬ Contracted t contract x y) :
    (tree t contract).Adj (project t contract x) (project t contract y) := by
  obtain ⟨e,h⟩ := endpoints t edge
  have keep : e ∉ contract := fun hc => stay ⟨e,h,hc⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact remains t contract e keep
  · exact (remains t contract e keep).symm

variable (a : Action G V t) (inv : Invariant t contract a)

include inv in
theorem elliptic_on_retained_subtree (H : Subgroup G) (S : Set V) (occupied : S.Nonempty)
    (connected : ((graph t).induce S).Preconnected)
    (retained : ∀ x ∈ S, ∀ y ∈ S, ¬ Contracted t contract x y)
    (stable : ∀ g ∈ H, ∀ x ∈ S, a.act g x ∈ S) :
    Refinement.Elliptic (action t contract a inv) H → ∃ x ∈ S, H ≤ Fix a x := by
  rintro ⟨w, h⟩
  let proj := project t contract
  let J := proj '' S
  let put (x : S) : J := ⟨proj x.val, x.val, x.property,rfl⟩
  have onto : Function.Surjective put := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let gmap : (graph t).induce S →g (graph (tree t contract)).induce J :=
    ⟨put, fun {x y} e => retained_edge_map t contract x.val y.val e (retained _ x.property _ y.property)⟩
  have path : ((graph (tree t contract)).induce J).Preconnected := by
    intro x y
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact (connected u v).map gmap
  have still : ∀ g ∈ H, ∀ y ∈ J, (action t contract a inv).act g y ∈ J := by
    rintro g hg y ⟨x,hx,rfl⟩
    exact ⟨a.act g x,stable g hg x hx,(project_equivariant t contract a inv g x).symm⟩
  obtain ⟨y,hy,fix⟩ := SubtreeProjection.fixed_in_subtree (action t contract a inv) H J
    (occupied.image proj) path still w h
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨x,hx,fun g hg => ?_⟩
  apply injective_on_subtree t contract S connected retained (stable g hg x hx) hx
  exact (project_equivariant t contract a inv g x).symm.trans (fix hg)

#print axioms injective_on_subtree
#print axioms elliptic_on_retained_subtree
end WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
