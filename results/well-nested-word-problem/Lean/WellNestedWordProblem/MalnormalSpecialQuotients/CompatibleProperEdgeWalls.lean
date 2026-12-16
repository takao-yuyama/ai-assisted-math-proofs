import WellNestedWordProblem.MalnormalSpecialQuotients.SynchronizedSpecialIncidences
import WellNestedWordProblem.MalnormalSpecialQuotients.ExtendedEdgeWallMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedNativeWallBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.WallCutNearStabilizer
import WellNestedWordProblem.MalnormalSpecialQuotients.VisibleWallBank

/-! The common edge family is constructed from a finite special model
of the actual common trace in the two incident vertex groups. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Development
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {H L R T U V : Type} [GroupLaw H] [GroupLaw L] [GroupLaw R]
variable {evH : T→H} {evL : U→L} {evR : V→R}
variable {mL : Marking evL} {mR : Marking evR}

structure CompatibleProperEdgeWalls (mL : Marking evL) (mR : Marking evR) (f : H→*L) (g : H→*R) where
  Index : Type
  finiteIndex : Finite Index
  group : Index→Subgroup H
  left : MarkedCutBank mL Index
  right : MarkedCutBank mR Index
  traceL : ∀ i,(left.stabilizing i).comap f=group i
  traceR : ∀ i,(right.stabilizing i).comap g=group i
  side : CosetWall group→H→Bool
  natural : letI := cosetWallAction group; ∀ h w x,side (h • w) (h*x)=side w x
  finite : ∀ x y,(physicalSeparators side x y).Finite
  nonconstant : ∀ w,∃ x y,side w x≠side w y
  proper : ∀ r,{h : H | (physicalSeparators side 1 h).ncard≤r}.Finite
  readsL : letI := groupPointAction L; ∀ w x,
    cosetWallSide left.stabilizing left.sign left.stable (cosetWallEmbedding f group left.stabilizing traceL w) (f x)=side w x
  readsR : letI := groupPointAction R; ∀ w x,
    cosetWallSide right.stabilizing right.sign right.stable (cosetWallEmbedding g group right.stabilizing traceR w) (g x)=side w x

structure VisibleNativeOrbitBank (n : Marking evH) where
  W : Type
  action : MulAction H W
  I : Type
  finite : Finite I
  rep : I→W
  side : W→H→Bool
  natural : letI := action; ∀ h w x,side (h • w) (h*x)=side w x
  covers : letI := action; orbitBank (⊤ : Subgroup H) rep=Set.univ
  distinct : letI := action; ∀ i j (h : H),h • rep i=rep j → i=j
  qc : letI := action; ∀ i,∃ Q,IsQuasiconvex n (MulAction.stabilizer H (rep i)) Q
  away : letI := action; ∀ i,∃ D,∀ x y,(wordDistance n).d x y≤1 →
    ¬NearSet (wordDistance n) D x (MulAction.stabilizer H (rep i) : Set H) →
    ¬NearSet (wordDistance n) D y (MulAction.stabilizer H (rep i) : Set H) → side (rep i) x=side (rep i) y
  proper : ∀ r,{h : H | (physicalSeparators side 1 h).ncard≤r}.Finite
  visible : ∀ i,∃ x y,side (rep i) x≠side (rep i) y

private theorem visible_native_orbit_bank (n : Marking evH) (J : ℕ)
    (hyp : Rips.FourPoint (wordDistance n) J) (model : FiniteSpecialModel H) :
    Nonempty (VisibleNativeOrbitBank n) := by
  classical
  obtain ⟨A,W,finA,finW,E,sym,ir,X,o,⟨e⟩⟩ := model
  let _ := Fintype.ofFinite A
  let _ : MulAction H (NativeCarrierWall X o) := markedNativeWallAction X o e
  have nativeMoves := marked_native_wall_side_equivariant X o e ir
  let native := markedNativeWallSide X o e
  let act : MulAction H (VisibleWall native) := visibleWallAction native nativeMoves
  let _ := act
  let side (w : VisibleWall native) := native w.val
  have natural (g : H) (w : VisibleWall native) (x : H) : side (g • w) (g*x)=side w x :=
    nativeMoves g w.val x
  have finite (x : H) : {w : VisibleWall native | side w 1≠side w x}.Finite :=
    visible_wall_separators_finite native 1 x
      (native_carrier_separators_finite X o (orbitPoint X o e 1) (orbitPoint X o e x))
  obtain ⟨I,finiteI,rep,orbits,distinct⟩ := orbit_bank_with_distinct_orbits
    (visible_walls_have_orbit_bank native nativeMoves (marked_native_wall_orbit_bank X o e ir))
  let _ := finiteI
  let groups (i : I) := MulAction.stabilizer H (rep i)
  have qc (i : I) : ∃ Q,IsQuasiconvex n (groups i) Q := by
    change ∃ Q,IsQuasiconvex n (MulAction.stabilizer H (rep i)) Q
    rw [visible_wall_stabilizer native nativeMoves]
    exact marked_native_wall_stabilizer_quasiconvex X o e n J hyp ir (rep i).val
  have apart (i : I) := constant_away_from_wall_stabilizer n side natural finite (rep i)
  have proper (r : ℕ) : {h : H | (physicalSeparators side 1 h).ncard≤r}.Finite := by
    apply (marked_native_wall_separation_proper X o e n ir r).subset
    intro h near
    change (physicalSeparators native 1 h).ncard≤r
    rw [←visible_wall_separator_count native 1 h]
    exact near
  exact ⟨⟨_,act,I,finiteI,rep,side,natural,orbits,(fun i j h eq=>distinct i j ⟨h,Subgroup.mem_top _⟩ eq),
    qc,apart,proper,(fun i=>(rep i).property)⟩⟩

set_option maxHeartbeats 900000 in
private theorem compatible_proper_walls_from_edge_model
    (mH : Marking evH) (CH : ℕ) (hypH : Rips.FourPoint (wordDistance mH) CH)
    (CL : ℕ) (hypL : Rips.FourPoint (wordDistance mL) CL) (CR : ℕ) (hypR : Rips.FourPoint (wordDistance mR) CR)
    (f : H→*L) (injL : Function.Injective f) (g : H→*R) (injR : Function.Injective g)
    (C : SynchronizedSpecialIncidences mL mR f g) :
    Nonempty (CompatibleProperEdgeWalls mL mR f g) := by
  classical
  let K := C.edge
  let law : GroupLaw K := WNPlane.projectLaw K
  let _ := law
  let _ : K.FiniteIndex := C.edgeIndex
  let _ := C.leftIndex
  let _ := C.rightIndex
  obtain ⟨B,gen,n,J,hyp,_⟩ := finite_index_marking mH K CH hypH
  let engine := @Electric.Combing.toGroup K law
  have eq : engine=K.toGroup := Group.ext rfl
  have model : @FiniteSpecialModel K engine :=
    Eq.mp (congrArg (fun gr=>@FiniteSpecialModel K gr) eq.symm) C.edgeModel
  obtain ⟨B⟩ := visible_native_orbit_bank n J hyp model
  let _ : Group K := K.toGroup
  let _ : Monoid K := K.toGroup.toMonoid
  let _ : MulOneClass K := K.toGroup.toMulOneClass
  let act : @MulAction K B.W K.toGroup.toMonoid := {
    smul := B.action.smul
    one_smul := B.action.one_smul
    mul_smul := B.action.mul_smul }
  let _ := act
  let I := B.I
  let _ : Finite I := B.finite
  let rep := B.rep
  let side := B.side
  let groups (i : I) := @MulAction.stabilizer K B.W K.toGroup act (rep i)
  have natural (g : K) (w : B.W) (x : K) : side (g • w) (g*x)=side w x := B.natural g w x
  have qc : ∀ i,∃ Q,SetConvex (wordDistance n) (groups i : Set K) Q := B.qc
  have apart : ∀ i,∃ D,∀ x y,(wordDistance n).d x y≤1 →
      ¬NearSet (wordDistance n) D x (groups i : Set K) →
      ¬NearSet (wordDistance n) D y (groups i : Set K) → side (rep i) x=side (rep i) y := B.away
  have covers : orbitBank (⊤ : Subgroup K) rep=Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨i,h,eq⟩ := B.covers.symm ▸ Set.mem_univ w
    exact ⟨i,⟨h.val,Subgroup.mem_top _⟩,eq⟩
  have stable (i : I) (k : K) (hk : k∈groups i) (x : K) : side (rep i) (k*x)=side (rep i) x := by
    have fix : k • rep i=rep i := hk
    simpa only [fix] using natural k (rep i) x
  obtain ⟨read,left,right,exactRead,move,lTrace,rTrace,lAgrees,rAgrees⟩ :=
    common_edge_cut_bank_extends_to_both_vertices K mH n J hyp groups (side ∘ rep) qc apart stable
      mL CL hypL f injL C.leftNear C.left C.leftModel C.leftTrace
      mR CR hypR g injR C.rightNear C.right C.rightModel C.rightTrace
  let traceL : ∀ i,(left.stabilizing i).comap f=extendedEdgeWallGroup K rep i := lTrace
  let traceR : ∀ i,(right.stabilizing i).comap g=extendedEdgeWallGroup K rep i := rTrace
  let sides := extendedEdgeWallSide K rep side read natural move
  have locallyFinite := extended_edge_wall_separation_finite K rep side read natural move left f traceL lAgrees
  have proper := extended_edge_wall_separation_proper K rep side read natural move left f traceL lAgrees
    exactRead covers B.distinct B.proper
  have nonconstant := extended_edge_wall_sees_both_sides K rep side read natural move exactRead B.visible
  exact ⟨⟨I,B.finite,extendedEdgeWallGroup K rep,left,right,traceL,traceR,sides,
    extended_edge_wall_side_natural K rep side read natural move,locallyFinite,nonconstant,proper,
    extended_edge_wall_reads_at_vertex K rep side read natural move left f traceL lAgrees,
    extended_edge_wall_reads_at_vertex K rep side read natural move right g traceR rAgrees⟩⟩

theorem compatible_proper_edge_walls
    (mH : Marking evH) (CH : ℕ) (hypH : Rips.FourPoint (wordDistance mH) CH)
    (CL : ℕ) (hypL : Rips.FourPoint (wordDistance mL) CL) (CR : ℕ) (hypR : Rips.FourPoint (wordDistance mR) CR)
    (f : H→*L) (injL : Function.Injective f) (nearL : ∃ Q,IsQuasiconvex mL f.range Q)
    (g : H→*R) (injR : Function.Injective g) (nearR : ∃ Q,IsQuasiconvex mR g.range Q)
    (modelL : VirtualFiniteSpecialModel L) (modelR : VirtualFiniteSpecialModel R) :
    Nonempty (CompatibleProperEdgeWalls mL mR f g) := by
  obtain ⟨C⟩ := synchronized_special_incidences mL CL hypL mR CR hypR f injL nearL g injR nearR modelL modelR
  exact compatible_proper_walls_from_edge_model mH CH hypH CL hypL CR hypR f injL g injR C

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.compatible_proper_edge_walls
