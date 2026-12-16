import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralSplices

/-! Use physical splices to compare a folded graph with a maximal
admissible B-immersion when its Whitehead pieces are uncut. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

abbrev ReadEdges := {e : G.E' // ∃ s : G.Visit, (G.dart s).1 = e}

theorem flag_edge (f : WellNestedWordProblem.GraphPair.Flag G.Visit) : ∃ s : G.Visit, (G.dart s).1 = (G.flagDart f).1 := by
  rcases f with ⟨s,b⟩
  cases b
  · exact ⟨G.next.symm s,rfl⟩
  · exact ⟨s,rfl⟩

def oriented (a : G.ReadEdges) (b : Bool) : G.Darts (initialEnd G.src G.dst (a.val,b)) := by
  refine ⟨(a.val,b), ?_⟩
  obtain ⟨s,eq⟩ := a.property
  have chooseFlag : ∃ f : WellNestedWordProblem.GraphPair.Flag G.Visit, G.flagDart f = (a.val,b) := by
    rcases signs (x := G.dart s) (y := (a.val,b)) eq.symm with same | rev
    · exact ⟨(s,true),same.symm⟩
    · exact ⟨cross G.next (s,true), (G.flag_cross (s,true)).trans rev.symm⟩
  obtain ⟨f,eq⟩ := chooseFlag
  exact ⟨f,(G.flag_origin f).symm.trans (congrArg (initialEnd G.src G.dst) eq),eq⟩

section

variable [Fintype I]

theorem occupied_at (a : G.ReadEdges) (b : Bool) :
    Displayed.occupied G.localPiece (initialEnd G.src G.dst (a.val,b)) (G.label a.val) b :=
  (G.occupied_iff_germ _ _ _).mpr ⟨⟨G.oriented a b,rfl⟩⟩

/-- Every edge traversed by a peripheral loop is recovered from its
oriented occupied germ in the folded graph. -/
noncomputable def endpoints (folded : Folded G.src G.dst G.label) (b : Bool) :
    G.ReadEdges ≃ Σ v : G.V, {e : E // Displayed.occupied G.localPiece v e b} := by
  let mark (a : G.ReadEdges) :
      Σ v : G.V, {e : E // Displayed.occupied G.localPiece v e b} :=
    ⟨initialEnd G.src G.dst (a.val,b), ⟨G.label a.val,G.occupied_at a b⟩⟩
  refine Equiv.ofBijective mark ⟨?_,?_⟩
  · intro a a' eq
    have site := congrArg Sigma.fst eq
    have name := congrArg (fun x : Σ v : G.V, {e : E // Displayed.occupied G.localPiece v e b} => x.2.val) eq
    have darts : (a.val,b) = (a'.val,b) := G.folded_dart_eq folded site (Prod.ext name rfl)
    exact Subtype.ext (congrArg Prod.fst darts)
  · rintro ⟨v,e,hit⟩
    obtain ⟨⟨a,label⟩⟩ := (G.occupied_iff_germ v e b).mp hit
    obtain ⟨f,_,eq⟩ := a.property
    have passes := G.flag_edge f
    rw [eq] at passes
    have sign : a.val.2 = b := congrArg Prod.snd label
    have name : G.label a.val.1 = e := congrArg Prod.fst label
    have dart : (a.val.1,b) = a.val := Prod.ext rfl sign.symm
    have site : initialEnd G.src G.dst (a.val.1,b) = v := by
      rw [dart]
      exact G.dart_origin v a
    refine ⟨⟨a.val.1,passes⟩, Sigma.ext site ?_⟩
    exact (Subtype.heq_iff_coe_eq (fun x =>
      Iff.of_eq (congrArg (fun u => Displayed.occupied G.localPiece u x b) site))).mpr name

abbrev LabeledEdges (e : E) := {a : G.ReadEdges // G.label a.val = e}

noncomputable def endpointsLabel (folded : Folded G.src G.dst G.label) (e : E) (b : Bool) :
    G.LabeledEdges e ≃ {v : G.V // Displayed.occupied G.localPiece v e b} := by
  let mark (a : G.LabeledEdges e) : {v : G.V // Displayed.occupied G.localPiece v e b} :=
    ⟨initialEnd G.src G.dst (a.val.val,b),
      Eq.mp (congrArg (fun label =>
        Displayed.occupied G.localPiece (initialEnd G.src G.dst (a.val.val,b)) label b)
          a.property) (G.occupied_at a.val b)⟩
  refine Equiv.ofBijective mark ⟨?_,?_⟩
  · intro a a' eq
    have site := congrArg Subtype.val eq
    have name := a.property.trans a'.property.symm
    have darts : (a.val.val,b) = (a'.val.val,b) :=
      G.folded_dart_eq folded site (Prod.ext name rfl)
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst darts))
  · intro v
    obtain ⟨a,eq⟩ := (G.endpoints folded b).surjective ⟨v.val,⟨e,v.property⟩⟩
    have name : G.label a.val = e :=
      congrArg (fun x : Σ v : G.V, {e : E // Displayed.occupied G.localPiece v e b} => x.2.val) eq
    exact ⟨⟨a,name⟩, Subtype.ext (congrArg Sigma.fst eq)⟩

noncomputable def crossing (folded : Folded G.src G.dst G.label) (e : E) :
    {v : G.V // Displayed.occupied G.localPiece v e true} ≃
      {v : G.V // Displayed.occupied G.localPiece v e false} :=
  (G.endpointsLabel folded e true).symm.trans (G.endpointsLabel folded e false)

noncomputable def crossingSplice (folded : Folded G.src G.dst G.label) (e : E)
    (v : {v : G.V // Displayed.occupied G.localPiece v e true}) :
    LocalPiece.Splice (G.localPiece v.val) (G.localPiece ((G.crossing folded e) v).val) (e,true) := by
  let a := (G.endpointsLabel folded e true).symm v
  have site : G.src a.val.val = v.val :=
    congrArg Subtype.val ((G.endpointsLabel folded e true).apply_symm_apply v)
  change LocalPiece.Splice (G.localPiece v.val) (G.localPiece (G.dst a.val.val)) (e,true)
  rw [← site]
  let spliceType (j : E) := LocalPiece.Splice (G.localPiece (G.src a.val.val))
    (G.localPiece (G.dst a.val.val)) (j,true)
  exact Eq.mp (congrArg spliceType a.property) (G.splice folded (a.val.val,true))

/-- When the local pieces are uncut, the physical graph gives the
required comparison with the fixed maximum. The numerator counts the
edges traversed by the marked loops. -/
theorem compare_folded [Fintype E] (M : FoldedMaximum w)
    (folded : Folded G.src G.dst G.label)
    (uncut : ∀ v, (G.localPiece v).Uncut)
    (used : ∀ v, (G.localPiece v).used.Nonempty)
    (d : ℕ) (pos : 0 < d) (cover : ∀ t : Tag w, Nat.card {v : G.V // t ∈ G.used v} = d) :
    ((Nat.card G.ReadEdges : ℚ) - Nat.card G.V) / d ≤
      ((Nat.card ((system w).MiddleEdge M.count) : ℚ) - Nat.card (Vertices M.count)) / M.degree :=
  Displayed.compare_physical G.localPiece M G.ReadEdges uncut used (G.endpoints folded true)
    (G.crossing folded) (G.crossingSplice folded) d pos cover

end

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.endpoints
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.crossingSplice
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.compare_folded
