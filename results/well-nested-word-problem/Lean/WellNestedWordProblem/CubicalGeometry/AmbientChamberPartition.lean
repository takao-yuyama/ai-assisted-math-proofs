import WellNestedWordProblem.CubicalGeometry.GluedChamberTree
import WellNestedWordProblem.CubicalGeometry.RegularChamberRefinement

/-! Use the actual ambient old chambers as the vertices of the
contraction tree in a newly glued chamber. This identification
allows its action and stabilizers to be computed in the ambient
group. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open SimpleGraph Relation
open scoped Pointwise
noncomputable section

variable {V U : Type} {B : Graded V}

abbrev ContainedSheetRegions (r : (V×U)→(V×U)→Prop) (S : Set (V×U)) :=
  {c : SheetRegions r // c.val⊆S}

def containedSheetGraph (r next : (V×U)→(V×U)→Prop)
    (inverse : ∀ {x y},next x y → next y x) (S : Set (V×U)) : SimpleGraph (ContainedSheetRegions r S) where
  Adj a b := a≠b ∧ ∃ x∈a.val.val,∃ y∈b.val.val,next x y
  symm := ⟨fun _ _ ⟨ne,x,hx,y,hy,edge⟩=>⟨ne.symm,y,hy,x,hx,inverse edge⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

private theorem ambient_old_component_reached (P T : PartialChamberSheets B U)
    (subset : ∀ {x y},P.liftedEdge x y → T.liftedEdge x y) (o : V×U)
    (x y : {x : V×U // ReflTransGen T.liftedEdge o x}) :
    (oldEdgesInChamber P T o).Reachable x y ↔ ReflTransGen P.liftedEdge x.val y.val := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .refl
    | cons e _ rest => exact ReflTransGen.head e rest
  · intro path
    have lifts (z : V×U) (r : ReflTransGen P.liftedEdge x.val z) :
        ∃ h : ReflTransGen T.liftedEdge o z,(oldEdgesInChamber P T o).Reachable x ⟨z,h⟩ := by
      induction r with
      | refl => exact ⟨x.property,.rfl⟩
      | tail _ e ih =>
        obtain ⟨h,w⟩ := ih
        exact ⟨h.tail (subset e),w.trans (Adj.reachable (G:=oldEdgesInChamber P T o) e)⟩
    obtain ⟨h,w⟩ := lifts y.val path
    exact w

def ambientChamberPartitionIso (P T : PartialChamberSheets B U)
    (subset : ∀ {x y},P.liftedEdge x y → T.liftedEdge x y) (o : V×U) (root : B.level o.1=0) :
    contractedSheetGraph (T.componentGrading o root).walkGraph (oldEdgesInChamber P T o) ≃g
      containedSheetGraph P.liftedEdge T.liftedEdge (fun {_ _}=>T.lifted_edge_symm) (reachedSites T.liftedEdge o) := by
  let F := oldEdgesInChamber P T o
  let Y := {x : V×U // ReflTransGen T.liftedEdge o x}
  let mapSite (x : Y) : ContainedSheetRegions P.liftedEdge (reachedSites T.liftedEdge o) :=
    ⟨sheetRegion P.liftedEdge x.val,fun z h=>x.property.trans
      (show ReflTransGen T.liftedEdge x.val z from by
        change ReflTransGen P.liftedEdge x.val z at h
        induction h with
        | refl => exact .refl
        | tail _ edge ih => exact ih.tail (subset edge))⟩
  have eqv (x y : Y) : mapSite x=mapSite y ↔ F.Reachable x y := by
    rw [ambient_old_component_reached P T (fun {_ _}=>subset) o x y]
    constructor
    · intro eq
      have reach : reachedSites P.liftedEdge x.val=reachedSites P.liftedEdge y.val :=
        congrArg (fun p=>p.val.val) eq
      have mem : y.val∈reachedSites P.liftedEdge y.val := ReflTransGen.refl
      rw [←reach] at mem
      exact mem
    · intro path
      exact Subtype.ext (Subtype.ext (reached_sites_eq_of_reach P.liftedEdge
        (fun {_ _}=>P.lifted_edge_symm) path))
  let f : F.ConnectedComponent → ContainedSheetRegions P.liftedEdge (reachedSites T.liftedEdge o) :=
    Quot.lift mapSite (fun _ _ eq=>(eqv _ _).mpr eq)
  have declared (x : Y) : f (F.connectedComponentMk x)=mapSite x := rfl
  have surj : Function.Surjective f := by
    intro c
    obtain ⟨z,read⟩ := c.val.property
    have belongs : z∈c.val.val := read ▸ (show z∈reachedSites P.liftedEdge z from ReflTransGen.refl)
    let site : Y := ⟨z,c.property belongs⟩
    exact ⟨F.connectedComponentMk site,Subtype.ext (Subtype.ext read)⟩
  have inj : Function.Injective f := by
    intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y =>
        intro eq
        exact ConnectedComponent.eq.mpr ((eqv x y).mp eq)
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_⟩
  intro a b
  change (containedSheetGraph P.liftedEdge T.liftedEdge (fun {_ _}=>T.lifted_edge_symm)
    (reachedSites T.liftedEdge o)).Adj (f a) (f b) ↔
    (contractedSheetGraph (T.componentGrading o root).walkGraph F).Adj a b
  constructor
  · rintro ⟨ne,x,hx,y,hy,edge⟩
    let p : Y := ⟨x,(f a).property hx⟩
    let q : Y := ⟨y,(f b).property hy⟩
    have region (c : ContainedSheetRegions P.liftedEdge (reachedSites T.liftedEdge o))
        (r : Y) (atR : r.val∈c.val.val) : mapSite r=c := by
      obtain ⟨z,read⟩ := c.val.property
      have has : ReflTransGen P.liftedEdge z r.val := by
        change r.val∈reachedSites P.liftedEdge z
        rwa [read]
      exact Subtype.ext (Subtype.ext ((reached_sites_eq_of_reach P.liftedEdge
        (fun {_ _}=>P.lifted_edge_symm) has).symm.trans read))
    exact ⟨fun h=>ne (congrArg f h),p,q,edge,inj ((declared p).trans (region (f a) p hx)),
      inj ((declared q).trans (region (f b) q hy))⟩
  · rintro ⟨ne,p,q,edge,aEq,bEq⟩
    have hx : p.val∈(mapSite p).val.val := ReflTransGen.refl
    have hy : q.val∈(mapSite q).val.val := ReflTransGen.refl
    rw [←declared p,aEq] at hx
    rw [←declared q,bEq] at hy
    exact ⟨fun h=>ne (inj h),p.val,hx,q.val,hy,edge⟩

variable {A : Type} [Group A] [MulAction A (V×U)]

@[instance_reducible] def containedSheetRegionAction
    (r : (V×U)→(V×U)→Prop) (moves : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (S : Set (V×U)) : MulAction (MulAction.stabilizer A S) (ContainedSheetRegions r S) :=
  let _ := sheetRegionAction r (fun g {_ _}=>moves g)
  { smul := fun g c=>⟨g.val • c.val,by
      rintro _ ⟨x,hx,rfl⟩
      have moved : g.val • x∈g.val • S := Set.smul_mem_smul_set (c.property hx)
      rwa [show g.val • S=S from g.property] at moved⟩
    one_smul := fun c=>Subtype.ext (one_smul A c.val)
    mul_smul := fun g h c=>Subtype.ext (mul_smul g.val h.val c.val) }

theorem contained_sheet_graph_moves (r next : (V×U)→(V×U)→Prop)
    (moves : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (nextMoves : ∀ (g : A) {x y},next x y → next (g • x) (g • y))
    (inverse : ∀ {x y},next x y → next y x) (S : Set (V×U)) :
    letI := containedSheetRegionAction r (fun g {_ _}=>moves g) S
    ∀ (g : MulAction.stabilizer A S) {a b : ContainedSheetRegions r S},
      (containedSheetGraph r next (fun {_ _}=>inverse) S).Adj a b →
        (containedSheetGraph r next (fun {_ _}=>inverse) S).Adj (g • a) (g • b) := by
  let _ := containedSheetRegionAction r (fun g {_ _}=>moves g) S
  rintro g a b ⟨ne,x,hx,y,hy,edge⟩
  exact ⟨fun eq=>ne ((MulAction.injective g) eq),g.val • x,Set.smul_mem_smul_set hx,
    g.val • y,Set.smul_mem_smul_set hy,nextMoves g.val edge⟩

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.ambientChamberPartitionIso
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.contained_sheet_graph_moves
