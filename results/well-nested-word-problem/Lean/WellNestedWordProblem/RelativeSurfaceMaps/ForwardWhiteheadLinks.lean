import WellNestedWordProblem.RelativeSurfaceMaps.ReducedPhysicalPaths
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralValence

/-! At the endpoint of a reduced rooted path, Whitehead links connect
the permitted continuations. At a nonempty prefix the excluded dart
is precisely the one leading back into that prefix. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w) (base : G.V)

/-- Literal words of reduced paths starting at the chosen vertex. -/
def basedWord (p : Word G.E') : Prop :=
  FreeGroup.IsReduced p ∧ ∃ u, Trace G.src G.dst base p u

theorem basedWord_nil : G.basedWord base [] := ⟨by simp [FreeGroup.IsReduced],base,.nil _⟩

theorem basedWord_prefix {p q : Word G.E'} (good : G.basedWord base q) (initial : p <+: q) :
    G.basedWord base p := by
  obtain ⟨tail,rfl⟩ := initial
  obtain ⟨u,walk⟩ := good.2
  obtain ⟨x,hit,_⟩ := (trace_append_iff G.src G.dst _ _).mp walk
  exact ⟨((reduced_append_iff _ _).mp good.1).1,x,hit⟩

theorem basedWord_snoc_iff {p : Word G.E'} {u : G.V} (walk : Trace G.src G.dst base p u)
    (reduced : FreeGroup.IsReduced p) (d : Lit G.E') :
    G.basedWord base (p ++ [d]) ↔
      initialEnd G.src G.dst d = u ∧ ∀ a ∈ p.getLast?, flip a ≠ d := by
  constructor
  · intro h
    obtain ⟨v,full⟩ := h.2
    obtain ⟨x,before,after⟩ := (trace_append_iff G.src G.dst _ _).mp full
    have place : x = initialEnd G.src G.dst d := ((trace_cons G.src G.dst d [] x v).mp after).1
    refine ⟨place.symm.trans (trace_end_unique G.src G.dst before walk),fun a ha => ?_⟩
    exact ((reduced_append_iff _ _).mp h.1).2.2 a ha d (by simp)
  · rintro ⟨site,away⟩
    refine ⟨(reduced_append_iff _ _).mpr ⟨reduced,by simp [FreeGroup.IsReduced],?_⟩,
      _,append_trace G.src G.dst walk (site ▸ single_trace G.src G.dst d)⟩
    intro a ha b hb
    have same : d = b := by simpa using hb
    exact same ▸ away a ha

/-- An actual peripheral turn at the endpoint of the given path. -/
def turnAt (p : Word G.E') (a b : Lit G.E') : Prop :=
  ∃ s : G.Visit, Trace G.src G.dst base p (G.vertex s) ∧
    G.flagDart (s,false) = a ∧ G.flagDart (s,true) = b

private def dartFromEdge (read : G.EdgesRead) (u : G.V) (a : Lit G.E')
    (at_ : initialEnd G.src G.dst a = u) : G.Darts u :=
  ⟨a,by
    obtain ⟨s,hit⟩ := read a.1
    obtain ⟨f,spells,_⟩ := G.flag_over s a hit
    exact ⟨f,(G.flag_origin f).symm.trans ((congrArg (initialEnd G.src G.dst) spells).trans at_),spells⟩⟩

variable [Fintype I]

/-- Connectivity at the root, and connectivity after deleting the
backward dart elsewhere, give the local step of finite-prefix pruning. -/
theorem turnAt_connects_forward (read : G.EdgesRead)
    (links : ∀ v, let L := G.localPiece v
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b)
    (p : Word G.E') (valid : G.basedWord base p) (paint : Lit G.E' → Bool)
    (turns : ∀ a b, G.basedWord base (p ++ [a]) → G.basedWord base (p ++ [b]) →
      G.turnAt base p a b → paint a = paint b)
    (a b : Lit G.E') (ha : G.basedWord base (p ++ [a])) (hb : G.basedWord base (p ++ [b])) :
    paint a = paint b := by
  classical
  obtain ⟨u,walk⟩ := valid.2
  let L := G.localPiece u
  let x : L.V := G.dartFromEdge read u a ((G.basedWord_snoc_iff base walk valid.1 a).mp ha).1
  let y : L.V := G.dartFromEdge read u b ((G.basedWord_snoc_iff base walk valid.1 b).mp hb).1
  have turn (t : Tag w) (h : t ∈ L.used) :
      G.turnAt base p (L.endpoint t h false).val (L.endpoint t h true).val :=
    ⟨G.visitOf u t h, (G.visit_site u t h).symm ▸ walk,rfl,rfl⟩
  cases last : p.getLast? with
  | none =>
    have forward (d : L.V) : G.basedWord base (p ++ [d.val]) :=
      (G.basedWord_snoc_iff base walk valid.1 d.val).mpr ⟨G.dart_origin u d,by simp [last]⟩
    let onPart : L.Component → Bool := Quot.lift (fun d : L.V => paint d.val) (by
      rintro _ _ ⟨t,h,rfl,rfl⟩
      exact (turns _ _ (forward _) (forward _) (turn t h)).symm)
    exact congrArg onPart ((links u).2 x y)
  | some lastDart =>
    let back := flip lastDart
    let pivot : L.V := G.dartFromEdge read u back (trace_last_end G.src G.dst walk last)
    have forward (d : L.V) (other : d ≠ pivot) : G.basedWord base (p ++ [d.val]) := by
      apply (G.basedWord_snoc_iff base walk valid.1 d.val).mpr
      refine ⟨G.dart_origin u d,fun a ha eq => other (Subtype.ext ?_)⟩
      have same : lastDart = a := by simpa [last] using ha
      exact eq.symm.trans (congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip same.symm)
    have ax : x ≠ pivot := by
      intro eq
      exact ((G.basedWord_snoc_iff base walk valid.1 a).mp ha).2
        lastDart (by simp [last]) (congrArg Subtype.val eq).symm
    have by_ : y ≠ pivot := by
      intro eq
      exact ((G.basedWord_snoc_iff base walk valid.1 b).mp hb).2
        lastDart (by simp [last]) (congrArg Subtype.val eq).symm
    by_contra different
    obtain ⟨t,h,_,left,right,across⟩ := (links u).1.delete pivot
      (fun d => paint d.val) x y ((links u).2 _ _) ((links u).2 _ _) ax by_ different
    exact across (turns _ _ (forward _ left) (forward _ right) (turn t h))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.basedWord_snoc_iff
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.turnAt_connects_forward
