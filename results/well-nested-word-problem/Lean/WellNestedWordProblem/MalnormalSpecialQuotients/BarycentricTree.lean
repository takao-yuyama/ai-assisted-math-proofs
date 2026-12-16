import WellNestedWordProblem.MalnormalSpecialQuotients.AssembledTransverseWalls
import WNGeometryRootedPaths

/-! The rooted subdivision realizes each old edge by its two incident
halves. Projecting old darts to the new midpoints is equivariant and has
finite fibres. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open SimpleGraph MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {V : Type} {X : SimpleGraph V} (tree : X.IsTree) (o : V)

abbrev Midpoint := Upper (WNPlane.TreeAction.rooted tree o)

abbrev Node := V ⊕ Midpoint tree o

def graph : SimpleGraph (Node tree o) :=
  WellNestedWordProblem.Geometry.TreeSplitting.graph (subdivided (WNPlane.TreeAction.rooted tree o))

theorem is_tree : (graph tree o).IsTree := WellNestedWordProblem.Geometry.TreeSplitting.is_tree _

variable {G : Type} [GroupLaw G] [MulAction G V]
variable (moves : WNPlane.TreeAction.Preserves G X)

@[instance_reducible] def action : MulAction G (Node tree o) where
  smul g := (subdivide (WNPlane.TreeAction.action tree o moves)).act g
  one_smul := (subdivide (WNPlane.TreeAction.action tree o moves)).unit
  mul_smul := (subdivide (WNPlane.TreeAction.action tree o moves)).mul

theorem smul_primary (g : G) (v : V) :
    letI := action tree o moves
    g • (Sum.inl v : Node tree o)=Sum.inl (g • v) := rfl

theorem smul_midpoint (g : G) (m : Midpoint tree o) :
    letI := action tree o moves
    g • (Sum.inr m : Node tree o)=Sum.inr (moveEdge (WNPlane.TreeAction.action tree o moves) g m) := rfl

theorem preserves : letI := action tree o moves
    WNPlane.TreeAction.Preserves G (graph tree o) :=
  (subdivide (WNPlane.TreeAction.action tree o moves)).edge

theorem adjacent_primary_midpoint {v : V} {m : Midpoint tree o} :
    (graph tree o).Adj (.inl v) (.inr m) ↔ v=m.val ∨ v=(WNPlane.TreeAction.rooted tree o).parent m.val :=
  incident _ _

theorem goes_to_midpoint (v : V) {z : Node tree o} (e : (graph tree o).Adj (.inl v) z) :
    ∃ m,z=.inr m := by
  rcases different_types e with ⟨_,m,_,same⟩ | ⟨_,_,impossible,_⟩
  · exact ⟨m,same⟩
  · cases impossible

theorem goes_to_primary (m : Midpoint tree o) {z : Node tree o} (e : (graph tree o).Adj (.inr m) z) :
    ∃ v,z=.inl v := by
  rcases different_types e with ⟨_,_,impossible,_⟩ | ⟨v,_,_,same⟩
  · cases impossible
  · exact ⟨v,same⟩

theorem bypass_midpoint {x y : V} {m : Midpoint tree o}
    (left : (graph tree o).Adj (.inl x) (.inr m)) (right : (graph tree o).Adj (.inr m) (.inl y)) :
    x=y ∨ X.Adj x y := by
  have e : X.Adj m.val ((WNPlane.TreeAction.rooted tree o).parent m.val) :=
    (WNPlane.TreeAction.adjacency tree o _ _).mp (Or.inl ⟨m.property,rfl⟩)
  rcases (adjacent_primary_midpoint tree o).mp left with l|l <;>
    rcases (adjacent_primary_midpoint tree o).mp right.symm with r|r
  · exact .inl (l.trans r.symm)
  · exact .inr (l.symm ▸ r.symm ▸ e)
  · exact .inr (l.symm ▸ r.symm ▸ e.symm)
  · exact .inl (l.trans r.symm)

def dartMidpoint (d : X.Dart) : Midpoint tree o :=
  (endpoints _ ((WNPlane.TreeAction.adjacency tree o _ _).mpr d.adj)).choose

theorem dart_midpoint_ends (d : X.Dart) :
    Ends (WNPlane.TreeAction.rooted tree o) (dartMidpoint tree o d) d.fst d.snd :=
  (endpoints _ ((WNPlane.TreeAction.adjacency tree o _ _).mpr d.adj)).choose_spec

theorem dart_midpoint_eq_iff (d : X.Dart) (m : Midpoint tree o) :
    dartMidpoint tree o d=m ↔ Ends (WNPlane.TreeAction.rooted tree o) m d.fst d.snd :=
  ⟨fun eq=>eq ▸ dart_midpoint_ends tree o d,ends_unique _ (dart_midpoint_ends tree o d)⟩

theorem dart_half_edges (d : X.Dart) :
    (graph tree o).Adj (.inl d.fst) (.inr (dartMidpoint tree o d)) ∧
    (graph tree o).Adj (.inr (dartMidpoint tree o d)) (.inl d.snd) := by
  rcases dart_midpoint_ends tree o d with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨(adjacent_primary_midpoint tree o).mpr (.inl l.symm),
      ((adjacent_primary_midpoint tree o).mpr (.inr r.symm)).symm⟩
  · exact ⟨(adjacent_primary_midpoint tree o).mpr (.inr r.symm),
      ((adjacent_primary_midpoint tree o).mpr (.inl l.symm)).symm⟩

theorem dart_midpoint_natural :
    letI := treeDartAction (G:=G) moves
    letI := action tree o moves
    ∀ (g : G) (d : X.Dart),
      (Sum.inr (dartMidpoint tree o (g • d)) : Node tree o)=g • Sum.inr (dartMidpoint tree o d) := by
  let _ := treeDartAction (G:=G) moves
  let _ := action tree o moves
  intro g d
  apply congrArg Sum.inr
  apply (dart_midpoint_eq_iff tree o _ _).mpr
  exact move_ends (WNPlane.TreeAction.action tree o moves) g (dart_midpoint_ends tree o d)

theorem dart_midpoint_finite_fibers (z : Node tree o) :
    Finite {d : X.Dart // (Sum.inr (dartMidpoint tree o d) : Node tree o)=z} := by
  classical
  cases z with
  | inl x =>
    let _ : IsEmpty {d : X.Dart // (Sum.inr (dartMidpoint tree o d) : Node tree o)=Sum.inl x} :=
      ⟨fun d=>nomatch d.property⟩
    infer_instance
  | inr m =>
    let p := WNPlane.TreeAction.rooted tree o
    let e : X.Dart := ⟨(m.val,p.parent m.val),(WNPlane.TreeAction.adjacency tree o _ _).mp (.inl ⟨m.property,rfl⟩)⟩
    let S : Finset X.Dart := {e,e.symm}
    let f (d : {d : X.Dart // (Sum.inr (dartMidpoint tree o d) : Node tree o)=Sum.inr m}) : S := by
      refine ⟨d.val,?_⟩
      have ends := (dart_midpoint_eq_iff tree o d.val m).mp (Sum.inr.inj d.property)
      rcases ends with ⟨l,r⟩|⟨l,r⟩
      · exact Finset.mem_insert.mpr (.inl (Dart.ext _ _ (Prod.ext l.symm r.symm)))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Dart.ext _ _ (Prod.ext r.symm l.symm))))
    exact Finite.of_injective f (fun _ _ eq=>Subtype.ext (congrArg (fun a : S=>a.val) eq))

theorem stabilizer_of_midpoint (safe : WithoutInversions G X) (d : X.Dart) :
    letI := action tree o moves
    MulAction.stabilizer G (Sum.inr (α:=V) (dartMidpoint tree o d))=edgeGroup G d.fst d.snd := by
  let _ := action tree o moves
  ext g
  have move := move_ends (WNPlane.TreeAction.action tree o moves) g (dart_midpoint_ends tree o d)
  constructor
  · intro h
    have fixed : moveEdge (WNPlane.TreeAction.action tree o moves) g (dartMidpoint tree o d)=
        dartMidpoint tree o d := Sum.inr.inj h
    rw [fixed] at move
    rcases dart_midpoint_ends tree o d with ⟨l,r⟩|⟨l,r⟩ <;> rcases move with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a.symm.trans l,b.symm.trans r⟩
    · exact ((safe g d.adj (b.symm.trans r)) (a.symm.trans l)).elim
    · exact ((safe g d.adj (a.symm.trans l)) (b.symm.trans r)).elim
    · exact ⟨b.symm.trans r,a.symm.trans l⟩
  · rintro ⟨l,r⟩
    change (Sum.inr (moveEdge (WNPlane.TreeAction.action tree o moves) g (dartMidpoint tree o d)) : Node tree o)=_
    apply congrArg Sum.inr
    change Ends _ _ (g • d.fst) (g • d.snd) at move
    have l' : g • d.fst=d.fst := l
    have r' : g • d.snd=d.snd := r
    rw [l',r'] at move
    exact ends_unique _ move (dart_midpoint_ends tree o d)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.dart_midpoint_finite_fibers
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.stabilizer_of_midpoint
