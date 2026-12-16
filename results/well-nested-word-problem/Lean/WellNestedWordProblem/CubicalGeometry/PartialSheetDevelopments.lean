import WellNestedWordProblem.CubicalGeometry.PartialChamberSheets
import Mathlib.Logic.Relation

/-! In a partially glued cover, the square condition eliminates
a peak of a lifted walk using the diamond in the base grading.
A component developed in gradings rooted at its vertices embeds
in the base graph and contains its induced edges. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation

variable {V U : Type} {B : Graded V}

def PartialChamberSheets.liftedEdge (P : PartialChamberSheets B U) (x y : V×U) : Prop :=
  B.edge x.1 y.1 ∧ P.edge x.1 y.1 x.2 y.2

theorem PartialChamberSheets.lifted_edge_symm (P : PartialChamberSheets B U) {x y : V×U}
    (e : P.liftedEdge x y) : P.liftedEdge y x :=
  ⟨B.symm e.1,(P.inverse e.1 _ _).mp e.2⟩

theorem PartialChamberSheets.reverse_lifted_path (P : PartialChamberSheets B U) {x y : V×U}
    (path : ReflTransGen P.liftedEdge x y) : ReflTransGen P.liftedEdge y x := by
  induction path with
  | refl => exact .refl
  | tail _ last ih => exact (ReflTransGen.single (P.lifted_edge_symm last)).trans ih

inductive PartialChamberSheets.UpChain (P : PartialChamberSheets B U) (o : V×U) : ℕ→V×U→Prop
  | empty : UpChain P o 0 o
  | step {n : ℕ} {x y : V×U} : UpChain P o n x → P.liftedEdge x y →
      B.level x.1+1=B.level y.1 → UpChain P o (n+1) y

theorem PartialChamberSheets.UpChain.length_at_endpoint {P : PartialChamberSheets B U}
    {o x : V×U} {n : ℕ} (p : P.UpChain o n x) : B.level o.1+n=B.level x.1 := by
  induction p with
  | empty => simp
  | step _ _ up ih => rw [←Nat.add_assoc,ih,up]

theorem PartialChamberSheets.UpChain.can_descend {P : PartialChamberSheets B U}
    {o x y : V×U} {n : ℕ} (start : B.level o.1=0) (p : P.UpChain o n x)
    (e : P.liftedEdge x y) (down : B.level y.1+1=B.level x.1) :
    ∃ m,P.UpChain o m y := by
  induction p generalizing y with
  | empty => omega
  | @step n u v p lift rise ih =>
    by_cases same : u.1=y.1
    · have sheet : u.2=y.2 := P.unique (B.symm lift.1)
        (P.lifted_edge_symm lift).2 (same.symm ▸ e.2)
      obtain rfl : u=y := Prod.ext same sheet
      exact ⟨n,p⟩
    · obtain ⟨d,du,dy,low⟩ := B.diamond lift.1 (B.symm e.1) rise down same
      have diff : v.1≠d := by
        intro eq
        rw [eq] at rise
        omega
      obtain ⟨s,fromU,fromY⟩ := P.square (B.symm lift.1) (B.symm du) e.1 (B.symm dy)
        same diff (P.lifted_edge_symm lift).2 e.2
      have newEdge : P.liftedEdge u (d,s) := ⟨B.symm du,fromU⟩
      obtain ⟨m,p'⟩ := ih newEdge low
      have toward : P.liftedEdge (d,s) y := ⟨dy,(P.inverse (B.symm dy) _ _).mp fromY⟩
      exact ⟨m+1,p'.step toward (by change B.level d+1=B.level y.1; omega)⟩

theorem PartialChamberSheets.up_chain_of_reachable (P : PartialChamberSheets B U)
    {o x : V×U} (start : B.level o.1=0) (path : ReflTransGen P.liftedEdge o x) :
    ∃ n,P.UpChain o n x := by
  induction path with
  | refl => exact ⟨0,.empty⟩
  | tail _ step ih =>
    obtain ⟨n,p⟩ := ih
    rcases B.layers step.1 with up|down
    · exact ⟨n+1,p.step step up⟩
    · exact p.can_descend start step down

theorem PartialChamberSheets.same_sheet_over_root_of_reachable (P : PartialChamberSheets B U)
    {o x : V×U} (start : B.level o.1=0) (path : ReflTransGen P.liftedEdge o x)
    (projects : x.1=o.1) : x=o := by
  obtain ⟨n,p⟩ := P.up_chain_of_reachable start path
  have length := p.length_at_endpoint
  rw [projects] at length
  obtain rfl : n=0 := by omega
  cases p
  rfl

theorem PartialChamberSheets.induced_edge_of_reachable (P : PartialChamberSheets B U)
    {o x : V×U} (start : B.level o.1=0) (path : ReflTransGen P.liftedEdge o x)
    (adj : B.edge o.1 x.1) : P.liftedEdge o x := by
  obtain ⟨n,p⟩ := P.up_chain_of_reachable start path
  have length := p.length_at_endpoint
  have layer := B.layers adj
  obtain rfl : n=1 := by omega
  cases p with
  | step previous edge _ =>
    cases previous
    exact edge

def PartialChamberSheets.regrade (P : PartialChamberSheets B U) (D : Graded V)
    (same : D.edge=B.edge) : PartialChamberSheets D U where
  edge := P.edge
  inverse e s t := P.inverse (same ▸ e) s t
  unique := fun {_ _} e {_ _ _} l r=>P.unique (same ▸ e) l r
  square := fun {_ _ _ _} e f g h ne diag {_ _ _} l r=>
    P.square (same ▸ e) (same ▸ f) (same ▸ g) (same ▸ h) ne diag l r

theorem PartialChamberSheets.lifted_edge_regrade (P : PartialChamberSheets B U) (D : Graded V)
    (same : D.edge=B.edge) : (P.regrade D same).liftedEdge=P.liftedEdge := by
  funext x y
  exact propext (and_congr_left' (same ▸ Iff.rfl))

theorem PartialChamberSheets.developed_component_projection_injective
    (P : PartialChamberSheets B U)
    (centered : ∀ x : V,∃ D : Graded V,D.edge=B.edge ∧ D.level x=0)
    (o : V×U) :
    Function.Injective (fun p : {x : V×U // ReflTransGen P.liftedEdge o x}=>p.val.1) := by
  intro x y eq
  have path : ReflTransGen P.liftedEdge x.val y.val :=
    (P.reverse_lifted_path x.property).trans y.property
  obtain ⟨D,same,zero⟩ := centered x.val.1
  let Q := P.regrade D same
  have reach : ReflTransGen Q.liftedEdge x.val y.val := by
    rw [P.lifted_edge_regrade D same]
    exact path
  exact Subtype.ext (Q.same_sheet_over_root_of_reachable zero reach eq.symm).symm

theorem PartialChamberSheets.developed_component_has_induced_edges
    (P : PartialChamberSheets B U)
    (centered : ∀ x : V,∃ D : Graded V,D.edge=B.edge ∧ D.level x=0)
    {o x y : V×U} (px : ReflTransGen P.liftedEdge o x) (py : ReflTransGen P.liftedEdge o y)
    (e : B.edge x.1 y.1) : P.liftedEdge x y := by
  have path : ReflTransGen P.liftedEdge x y := (P.reverse_lifted_path px).trans py
  obtain ⟨D,same,zero⟩ := centered x.1
  let Q := P.regrade D same
  have reach : ReflTransGen Q.liftedEdge x y := by
    rw [P.lifted_edge_regrade D same]
    exact path
  have lift := Q.induced_edge_of_reachable zero reach (same.symm ▸ e)
  rwa [P.lifted_edge_regrade D same] at lift

end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.PartialChamberSheets.developed_component_projection_injective
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.PartialChamberSheets.developed_component_has_induced_edges
