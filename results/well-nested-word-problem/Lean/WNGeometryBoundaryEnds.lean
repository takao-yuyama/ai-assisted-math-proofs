import WNGeometryRayVisuality
import WNGeometryBoundaryCut

/-! Uniqueness of the unbounded component outside each finite obstacle
implies connectedness of the actual ordinary ray boundary. A uniform
shadow of each sufficiently distant vertex records its side of any
clopen partition, and the side persists along every outside edge. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible Set Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- All but finitely many vertices lie in a single path component of
the complement of every finite obstacle. -/
def OneEnded (ev:T→G) := ∀F:Set G,F.Finite → ∃B:Set G,B.Finite ∧
  ∀x∉B,∀y∉B,WalkIn (MullerSchupp.Layers.Edge ev) (fun z=>z∉F) x y

theorem unbounded_of_infinite (m:Marking ev) [Infinite G] : Unbounded m := by
  intro n
  by_contra! bad
  apply Set.infinite_univ (α:=G)
  exact (MullerSchupp.Treewidth.finiteBall m 1 n).finite_toSet.subset (fun x _=>
    MullerSchupp.Treewidth.contains_ball m 1 x n (bad x).le)

private theorem outside_walk (m:Marking ev) (ends:OneEnded ev) (r:Nat) :
    ∃n:Nat,∀x y:G,n≤(wordDistance m).d 1 x → n≤(wordDistance m).d 1 y →
      WalkIn (MullerSchupp.Layers.Edge ev) (fun z=>r≤(wordDistance m).d 1 z) x y := by
  classical
  let O := wordDistance m
  let F := (MullerSchupp.Treewidth.finiteBall m 1 r).toFinset
  obtain ⟨B,finite,same⟩ := ends F F.finite_toSet
  let n := finite.toFinset.sup (fun g=>O.d 1 g)+1
  have missing (x:G) (far:n≤O.d 1 x) : x∉B := by
    intro inside
    have h := Finset.le_sup (f:=fun g=>O.d 1 g) (finite.mem_toFinset.mpr inside)
    dsimp [n] at far; omega
  refine ⟨n,fun x y hx hy=>?_⟩
  apply WalkIn.map id (fun z hz=>?_) (fun _ _ e=>e) (same x (missing x hx) y (missing y hy))
  by_contra! small
  exact hz (List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 z r small.le))

theorem uniform_partition (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (U:Set (Boundary (wordDistance m) (1:G))) (clopen:IsClopen U) :
    ∃k:Nat,∀p q,Close p q k → (p∈U ↔ q∈U) := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  have each (p:X) : ∃j:Nat,∀q,Close p q j → (p∈U ↔ q∈U) := by
    by_cases inside:p∈U
    · obtain ⟨j,neigh⟩ := clopen.isOpen p inside
      exact ⟨j,fun q h=>⟨fun _=>neigh q h,fun _=>inside⟩⟩
    · obtain ⟨j,neigh⟩ := clopen.isClosed.isOpen_compl p inside
      exact ⟨j,fun q h=>⟨fun hh=>False.elim (inside hh),fun hh=>False.elim (neigh q h hh)⟩⟩
  choose depth fixed using each
  let patch (p:X) := interior {q | Close p q (depth p+C)}
  have cover : (univ:Set X) ⊆ ⋃p,patch p := fun p _=>mem_iUnion.mpr
    ⟨p,mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp p _)⟩
  obtain ⟨s,covers⟩ := isCompact_univ.elim_finite_subcover patch (fun _=>isOpen_interior) cover
  refine ⟨s.sup depth+C,?_⟩
  intro p q close
  obtain ⟨v,vIn,near⟩ := mem_iUnion₂.mp (covers (mem_univ p))
  have left : Close v p (depth v+C) := (show p∈{q | Close v q (depth v+C)} from interior_subset near)
  have right := both_comp C hyp 1 (depth v) left (both_mono (Nat.add_le_add_right (Finset.le_sup vIn) C) close)
  exact (fixed v p (both_mono (Nat.le_add_right ..) left)).symm.trans (fixed v q right)

theorem visual_adj (m:Marking ev) (C k:Nat) (U:Set (Boundary (wordDistance m) (1:G)))
    (uniform:∀p q,Close p q k → (p∈U ↔ q∈U))
    (p:G→Boundary (wordDistance m) (1:G))
    (near:∀x:G,(wordDistance m).d x ((repr (p x)).pt ((wordDistance m).d 1 x))≤4*C)
    (x y:G) (edge:MullerSchupp.Layers.Edge ev x y) (large:k+8*C+2≤(wordDistance m).d 1 x) :
    p x∈U ↔ p y∈U := by
  let O := wordDistance m
  let sz (g:G) := O.d 1 g
  obtain ⟨a,ha⟩ := edge
  have ed : O.d x y≤1 := by
    have g := m.read_le [a]; change m.norm.len (ev a*1)≤1 at g
    change y=x*ev a at ha
    change m.norm.len (x⁻¹*y)≤1; rw [ha]; simpa using g
  let r := repr (p x); let s := repr (p y)
  have px : O.d x (r.pt (sz x))≤4*C := near x
  have py : O.d y (s.pt (sz y))≤4*C := near y
  have one := O.triangle 1 x y
  have two := O.triangle 1 y x
  rw [O.symm y x] at two
  change sz y≤sz x+O.d x y at one
  change sz x≤sz y+O.d x y at two
  have gap : O.d (s.pt (sz y)) (s.pt (sz x))≤1 := by
    rcases Nat.le_total (sz y) (sz x) with le|le
    · rw [s.iso _ _ le]; omega
    · rw [O.symm,s.iso _ _ le]; omega
  have d₁ := O.triangle (r.pt (sz x)) x y
  have d₂ := O.triangle (r.pt (sz x)) y (s.pt (sz y))
  have d₃ := O.triangle (r.pt (sz x)) (s.pt (sz y)) (s.pt (sz x))
  rw [O.symm (r.pt (sz x)) x] at d₁
  exact uniform _ _ (checkpoint r s (sz x) (8*C+2) k (by change O.d (r.pt (sz x)) (s.pt (sz x))≤8*C+2; omega) large)

theorem connected_boundary (m:Marking ev) [Infinite G] (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (ends:OneEnded ev) : ConnectedSpace (Boundary (wordDistance m) (1:G)) := by
  classical
  let O := wordDistance m
  let X := Boundary O (1:G)
  let sz (g:G) := O.d 1 g
  let unb := unbounded_of_infinite m
  let _ : Nontrivial X := nontrivial_boundary m C hyp unb
  apply connectedSpace_iff_clopen.mpr
  refine ⟨inferInstanceAs (Nonempty X),?_⟩
  intro U clopen
  obtain ⟨k,uniform⟩ := uniform_partition m C hyp U clopen
  choose p near using visual m C hyp unb
  let R := k+8*C+2
  have adj := visual_adj m C k U uniform p near
  have constant (u v:X) : u∈U ↔ v∈U := by
    obtain ⟨n,joined⟩ := outside_walk m ends R
    let t := max n R
    let x := (repr u).pt t; let y := (repr v).pt t
    have lx : sz x=t := (repr u).rad t
    have ly : sz y=t := (repr v).rad t
    have endClose (a:X) : a∈U ↔ p ((repr a).pt t)∈U := by
      let g := (repr a).pt t
      have prox := near g
      have atT : (wordDistance m).d 1 g=t := (repr a).rad t
      rw [atT] at prox
      exact uniform _ _ (checkpoint _ _ t (4*C) k prox (by have h:=Nat.le_max_right n R; dsimp [R] at h; omega))
    have path := joined x y (by change n≤sz x; rw [lx]; exact Nat.le_max_left ..)
      (by change n≤sz y; rw [ly]; exact Nat.le_max_left ..)
    have walkConst {a b:G} (w:WalkIn (MullerSchupp.Layers.Edge ev) (fun z=>R≤sz z) a b) : p a∈U ↔ p b∈U := by
      induction w with
      | nil => exact Iff.rfl
      | snoc path e _ ih => exact ih.trans (adj _ _ e path.last)
    exact (endClose u).trans ((walkConst path).trans (endClose v).symm)
  rcases U.eq_empty_or_nonempty with empty|⟨u,inside⟩
  · exact Or.inl empty
  · exact Or.inr (eq_univ_of_forall (fun v=>(constant u v).mp inside))

/-- The puncture with at least two ends can be located on an individual
signed peripheral axis. The result uses local connectedness alone. -/
theorem one_ended_axis_puncture {J I:Type} {A:Axes G J I}
    (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [Infinite G] (ends:OneEnded ev) [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃(p:Boundary (wordDistance m) (1:G)) (g:G) (j:J) (sign:Bool),
      Shadows m (repr p) (axis g (A.gen (A.base j)) sign) ∧ ∃e f:PunctureEnds.EndAt p,e≠f := by
  let X := Boundary (wordDistance m) (1:G)
  obtain ⟨⟨B,blocked⟩,embedded,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let _ : ConnectedSpace X := connected_boundary m C hyp ends
  let _ : Nontrivial X := nontrivial_boundary m C hyp (unbounded_of_infinite m)
  obtain ⟨compact,metrizable⟩ := compact_metrizable m C hyp
  let _ : CompactSpace X := compact
  let _ : TopologicalSpace.MetrizableSpace X := metrizable
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let D := {p:X | PeripheralRay m P (repr p).pt}
  have count : D.Countable := exceptional_countable m P big C hyp
  let _ : TotallySeparatedSpace (Dᶜ:Set X) := nonperipheral_totally_separated m P sound big embedded C hyp B blocked
  have td : IsTotallyDisconnected Dᶜ := totallyDisconnectedSpace_subtype_iff.mp (inferInstanceAs (TotallyDisconnectedSpace (Dᶜ:Set X)))
  obtain ⟨p,⟨g,j,R,near⟩,U,op,conn,hp,cut⟩ := Punctures.local_cut_in_countable_poles count td
  obtain ⟨sign,tracks⟩ := peripheral_shadows m P big (repr p) g j R near
  exact ⟨p,g,j,sign,tracks,PunctureEnds.ends_at_local_cut_lc op conn p hp cut⟩

#print axioms one_ended_axis_puncture
#print axioms connected_boundary
end WellNestedWordProblem.Geometry.RayBoundary
