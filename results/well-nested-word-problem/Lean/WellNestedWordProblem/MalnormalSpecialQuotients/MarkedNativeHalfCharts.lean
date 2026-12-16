import WellNestedWordProblem.MalnormalSpecialQuotients.NativeHalfEdgeAssembly
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedVertexPortBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEdgeWallStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.OriginalTransverseTraces

/-! The marked vertex banks and the common edge bank supply
the primary and midpoint charts of the subdivided tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

variable {G V T : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {ev : T → G}
variable (tree : X.IsTree) (o : V) [Fact (WNPlane.TreeAction.Preserves G X)]
local notation "moves" => (Fact.out : WNPlane.TreeAction.Preserves G X)
local instance instMulActionNode_wNMSQTMarkedNativeHalfCharts : MulAction G (Node tree o) := action tree o moves

variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (mark : ∀ i : Orbit G V,OrbitMarking m i)
variable (e : X.Dart)
local notation "H" => (edgeGroup G e.fst e.snd)
local notation "A" => (fun i : Orbit G V => MulAction.stabilizer G i.out)
private abbrev edgeEngine : Group H :=
  @Electric.Combing.toGroup H (@WNPlane.projectLaw H (H).toGroup)
local instance instGroupSubtypeMemSubgroupEdgeGroupFstSnd_wNMSQTMarkedNativeHalfCharts : Group H := edgeEngine e
local instance instGroupSubtypeMemSubgroupStabilizerOut_wNMSQTMarkedNativeHalfCharts (i : Orbit G V) : Group (A i) :=
  @Electric.Combing.toGroup (A i) (@WNPlane.projectLaw (A i) (A i).toGroup)
variable (E : CompatibleProperEdgeWalls (mark (vertexClass G e.fst)).marking
  (mark (vertexClass G e.snd)).marking (firstOrbitIncidence e.fst e.snd) (secondOrbitIncidence e.fst e.snd))
local notation "K" => OrientedEdgeWall (CosetWall E.group)
local notation "sign" => orientedEdgeWallSide E.side
local instance instMulActionSubtypeMemSubgroupEdgeGroupFstSndCosetWallIndexStabilizerOutVertexClassLettersGroup_wNMSQTMarkedNativeHalfCharts : @MulAction H (CosetWall E.group) (edgeEngine e).toMonoid := cosetWallAction E.group
local instance instMulActionSubtypeMemSubgroupEdgeGroupFstSndOrientedEdgeWallCosetWallIndexStabilizerOutVertexClassLettersGroup_wNMSQTMarkedNativeHalfCharts : @MulAction H K (edgeEngine e).toMonoid :=
  @orientedEdgeWallAction H (CosetWall E.group) (edgeEngine e) (cosetWallAction E.group)
local instance instMulActionSubtypeMemSubgroupEdgeGroupFstSnd_wNMSQTMarkedNativeHalfCharts : @MulAction H H (edgeEngine e).toMonoid := @groupPointAction H (edgeEngine e)

def primaryAmbientChart (i : Orbit G V) (B : ProperVertexWallChart (mark i).marking) :
    AmbientLocalWallChart m (A i) := {
  W := B.W
  U := B.U
  wallAction := {smul := B.wallAction.smul, one_smul := B.wallAction.one_smul, mul_smul := B.wallAction.mul_smul}
  siteAction := {smul := B.siteAction.smul, one_smul := B.siteAction.one_smul, mul_smul := B.siteAction.mul_smul}
  side := B.side
  natural := B.natural
  wallBank := B.walls
  stabilizers := fun w => (mark i).quasiconvex_transfer _ |>.mp (B.stabilizers w)
  inhabited := B.inhabited
  finite := B.locallyFinite
  proper := B.proper }

include mark E in
set_option maxHeartbeats 1100000 in
def midpointAmbientChart (δ : ℕ) (hyper : Rips.FourPoint (wordDistance m) δ)
    (Q : ℕ) (near : IsQuasiconvex m H Q) : AmbientLocalWallChart m H := by
  let _ : Finite E.Index := E.finiteIndex
  let wall : @MulAction H K (edgeEngine e).toMonoid :=
    @orientedEdgeWallAction H (CosetWall E.group) (edgeEngine e) (cosetWallAction E.group)
  let nativeWall : @MulAction H K (H).toGroup.toMonoid :=
    {smul := wall.smul, one_smul := wall.one_smul, mul_smul := wall.mul_smul}
  let _ : Monoid H := (edgeEngine e).toMonoid
  let _ : MulAction H (CosetWall E.group) := cosetWallAction E.group
  let _ : MulAction H H := @groupPointAction H (edgeEngine e)
  have properBase (r : ℕ) : {h : H | (physicalSeparators E.side 1 (h • (1 : H))).ncard≤r}.Finite := by
    change {h : H | (physicalSeparators E.side 1 (h * 1)).ncard≤r}.Finite
    simpa only [mul_one] using E.proper r
  refine {
    W := K
    U := H
    wallAction := nativeWall
    siteAction := @groupPointAction H (H).toGroup
    side := sign
    natural := oriented_edge_wall_side_moves E.side E.natural
    wallBank := oriented_edge_wall_orbit_bank (coset_walls_have_finitely_many_orbits E.group)
    stabilizers := marked_edge_wall_stabilizers_quasiconvex mark e.fst e.snd E δ Q hyper near
    inhabited := ⟨1⟩
    finite := fun x y=>oriented_edge_separators_finite E.side x y (E.finite x y)
    proper := oriented_edge_wall_separation_proper E.side 1 E.natural E.finite properBase }

private theorem primary_stabilizer_eq (v : V) :
    MulAction.stabilizer G (Sum.inl v : Node tree o)=MulAction.stabilizer G v := by
  ext g
  change g • (Sum.inl v : Node tree o)=.inl v ↔ g • v=v
  rw [smul_primary tree o moves]
  exact Sum.inl_injective.eq_iff

private def chartWithEqualSubgroup {B D : Subgroup G} (eq : B=D) (P : AmbientLocalWallChart m B) :
    AmbientLocalWallChart m D :=
  P.conjugatedTo m C hyp 1 (MulEquiv.subgroupCongr eq) (by
    intro h
    change h.val=MulAut.conj 1 h.val
    simp only [MulAut.conj_apply,one_mul,inv_one,mul_one])

private theorem half_group_eq (safe : WithoutInversions G X) (b : Bool) :
    edgeGroup G (halfEdgeRepresentative tree o e b).fst (halfEdgeRepresentative tree o e b).snd=H := by
  cases b
  · exact first_half_dart_stabilizer tree o moves safe e
  · exact (first_half_dart_stabilizer tree o moves safe e.symm).trans (inf_comm ..)

private def halfwayGroup (safe : WithoutInversions G X) (b : Bool) :
    edgeGroup G (halfEdgeRepresentative tree o e b).fst (halfEdgeRepresentative tree o e b).snd ≃* H :=
  MulEquiv.subgroupCongr (half_group_eq tree o e safe b)

variable (safe : WithoutInversions G X)
variable (B : ∀ i : Orbit G V,VertexIncidenceWallCharts (mark i).marking
  (incidenceAt e.fst e.snd i) E.side)
variable (Q : ℕ) (near : IsQuasiconvex m (edgeGroup G e.fst e.snd) Q)
local notation "J" => (Orbit G V ⊕ Unit)
local notation "rep" => subdivisionOrbitRepresentative (G:=G) tree o e

include mark E safe B Q near in
private def nativeHalfChart (δ : ℕ) (hyper : Rips.FourPoint (wordDistance m) δ) :
    ∀ j : J, AmbientLocalWallChart m (MulAction.stabilizer G (rep j))
  | .inl i => chartWithEqualSubgroup m δ hyper (primary_stabilizer_eq (G:=G) tree o i.out).symm
      (primaryAmbientChart m mark i (B i).chart)
  | .inr _ => chartWithEqualSubgroup m δ hyper (stabilizer_of_midpoint tree o moves safe e).symm
      (midpointAmbientChart m mark e E δ hyper Q near)

private abbrev halfEdgeGroup (b : Bool) : Subgroup G :=
  edgeGroup G (halfEdgeRepresentative tree o e b).fst (halfEdgeRepresentative tree o e b).snd

include safe in
@[instance_reducible] private def halfWallAction (b : Bool) :
    @MulAction (halfEdgeGroup (G:=G) tree o e b) K (halfEdgeGroup (G:=G) tree o e b).toGroup.toMonoid := by
  let _ : Monoid H := (edgeEngine e).toMonoid
  let _ : Monoid (halfEdgeGroup (G:=G) tree o e b) := (halfEdgeGroup (G:=G) tree o e b).toGroup.toMonoid
  exact MulAction.compHom K (halfwayGroup tree o e safe b).toMonoidHom

include safe in
@[instance_reducible] private def halfPointAction (b : Bool) :
    @MulAction (halfEdgeGroup (G:=G) tree o e b) H (halfEdgeGroup (G:=G) tree o e b).toGroup.toMonoid := by
  let _ : Monoid H := (edgeEngine e).toMonoid
  let _ : Monoid (halfEdgeGroup (G:=G) tree o e b) := (halfEdgeGroup (G:=G) tree o e b).toGroup.toMonoid
  exact MulAction.compHom H (halfwayGroup tree o e safe b).toMonoidHom

private def primaryHalfPort (b : Bool) :
    letI := (halfEdgeGroup (G:=G) tree o e b).toGroup
    letI := halfWallAction tree o m mark e E safe b
    letI := halfPointAction tree o e safe b
    let i := vertexClass G (chosenEndpoint e.fst e.snd b)
    let j : J := .inl i
    SingleRepresentativePort m (rep j) (nativeHalfChart tree o m mark e E safe B Q near C hyp j)
      sign (edgeGroup G (halfEdgeRepresentative tree o e b).fst (halfEdgeRepresentative tree o e b).snd).subtype
      (halfEdgeRepresentative tree o e b).fst := by
  let _ : Group (halfEdgeGroup (G:=G) tree o e b) := (halfEdgeGroup (G:=G) tree o e b).toGroup
  let _ := halfWallAction tree o m mark e E safe b
  let _ := halfPointAction tree o e safe b
  let a := chosenEndpoint e.fst e.snd b
  let i := vertexClass G a
  let f := incidenceAt e.fst e.snd i (⟨b,rfl⟩ : IncidentEnd e.fst e.snd i)
  let P := (B i).port (⟨b,rfl⟩ : IncidentEnd e.fst e.snd i)
  let e₀ := MulEquiv.subgroupCongr (primary_stabilizer_eq (G:=G) tree o i.out).symm
  let j := halfwayGroup tree o e safe b
  let t := vertexTransport G a
  refine {
    mover := t
    position := ?_
    subgroupMap := e₀.toMonoidHom.comp (f.comp j.toMonoidHom)
    action_match := ?_
    wall := P.wall
    site := P.site
    wall_moves := ?_
    site_moves := ?_
    reads := P.reads
    constant := P.constant }
  · have v : (halfEdgeRepresentative tree o e b).fst = (.inl a : Node tree o) := by cases b <;> rfl
    change t • (Sum.inl i.out : Node tree o)=_
    rw [v,smul_primary tree o moves,vertex_transport_smul]
  · intro h
    have r : (f (j h)).val = t⁻¹*h.val*t := by
      cases b <;> exact (MulAut.conj_apply _ _).trans (by rw [inv_inv] <;> rfl)
    change t*(f (j h)).val=h.val*t
    rw [r]
    group
  · intro h w
    let wall := @orientedEdgeWallAction H (CosetWall E.group) (edgeEngine e) (cosetWallAction E.group)
    change P.wall (wall.smul (j h) w)=(B i).chart.wallAction.smul (e₀.symm (e₀ (f (j h)))) (P.wall w)
    rw [e₀.symm_apply_apply]
    exact P.wall_moves (j h) w
  · intro h x
    let point := @groupPointAction H (edgeEngine e)
    change P.site (point.smul (j h) x)=(B i).chart.siteAction.smul (e₀.symm (e₀ (f (j h)))) (P.site x)
    rw [e₀.symm_apply_apply]
    exact P.site_moves (j h) x

private def midpointHalfPort (b : Bool) :
    letI := (halfEdgeGroup (G:=G) tree o e b).toGroup
    letI := halfWallAction tree o m mark e E safe b
    letI := halfPointAction tree o e safe b
    let j : J := .inr ()
    SingleRepresentativePort m (rep j) (nativeHalfChart tree o m mark e E safe B Q near C hyp j)
      sign (edgeGroup G (halfEdgeRepresentative tree o e b).fst (halfEdgeRepresentative tree o e b).snd).subtype
      (halfEdgeRepresentative tree o e b).snd := by
  let _ : Group (halfEdgeGroup (G:=G) tree o e b) := (halfEdgeGroup (G:=G) tree o e b).toGroup
  let _ := halfWallAction tree o m mark e E safe b
  let _ := halfPointAction tree o e safe b
  let i := halfwayGroup tree o e safe b
  let e₀ := MulEquiv.subgroupCongr (stabilizer_of_midpoint tree o moves safe e).symm
  refine {
    mover := 1
    position := ?_
    subgroupMap := e₀.toMonoidHom.comp i.toMonoidHom
    action_match := fun h=>by change (1:G)*h.val=h.val*1; rw [one_mul,mul_one]
    wall := Function.Embedding.refl K
    site := id
    wall_moves := ?_
    site_moves := ?_
    reads := fun _ _=>rfl
    constant := fun w miss _ _=> (miss ⟨w,rfl⟩).elim }
  · rw [one_smul]
    cases b
    · rfl
    · exact congrArg Sum.inr (midpoint_of_reversed_dart tree o e).symm
  · intro h w
    let wall := @orientedEdgeWallAction H (CosetWall E.group) (edgeEngine e) (cosetWallAction E.group)
    change wall.smul (i h) w = wall.smul (e₀.symm (e₀ (i h))) w
    rw [e₀.symm_apply_apply]
  · intro h x
    let point := @groupPointAction H (edgeEngine e)
    change point.smul (i h) x = point.smul (e₀.symm (e₀ (i h))) x
    rw [e₀.symm_apply_apply]

include tree o m C hyp mark E safe B Q near in
set_option maxHeartbeats 2200000 in
theorem original_tree_has_proper_principal_dual
    (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    [Finite (Orbit G V)]
    (almost : ∀ g∉H, Finite (H ⊓ (H).map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    ∃ seeds : List (Set G), ∃ _ : Discrete seeds,
      Nonempty (LocalFamily seeds) ∧ (∀ c : Finset (Orientation seeds),Good c → Finite (stabilizer c)) ∧
        ∀ d : X.Dart,transverseTrace (fun g : G=>g • e.fst) d∈orbits seeds := by
  let q := subdivisionOrbitEquiv tree o e one
  let _ : Finite (Orbit G (Node tree o)) := Finite.of_surjective q q.surjective
  let r (i : Orbit G (Node tree o)) := rep (q.symm i)
  let D (i : Orbit G (Node tree o)) : AmbientLocalWallChart m (MulAction.stabilizer G (r i)) :=
    nativeHalfChart tree o m mark e E safe B Q near C hyp (q.symm i)
  have reads (i : Orbit G (Node tree o)) : vertexClass G (r i)=i := q.apply_symm_apply i
  let left (b : Bool) := q (.inl (vertexClass G (chosenEndpoint e.fst e.snd b)))
  let right (_ : Bool) := q (.inr ())
  let first (b : Bool) :
      letI := (halfEdgeGroup (G:=G) tree o e b).toGroup
      letI := halfWallAction tree o m mark e E safe b
      letI := halfPointAction tree o e safe b
      SingleRepresentativePort m (r (left b)) (D (left b)) sign
        (halfEdgeGroup (G:=G) tree o e b).subtype (halfEdgeRepresentative tree o e b).fst := by
    let _ := (halfEdgeGroup (G:=G) tree o e b).toGroup
    let _ := halfWallAction tree o m mark e E safe b
    let _ := halfPointAction tree o e safe b
    let j : J := .inl (vertexClass G (chosenEndpoint e.fst e.snd b))
    let a := halfEdgeRepresentative tree o e b
    let F (j' : J) := SingleRepresentativePort m (rep j')
      (nativeHalfChart tree o m mark e E safe B Q near C hyp j') sign
      (edgeGroup G a.fst a.snd).subtype a.fst
    change F (q.symm (q j))
    have port : F j := primaryHalfPort tree o m C hyp mark e E safe B Q near b
    exact (q.symm_apply_apply j).symm ▸ port
  let last (b : Bool) :
      letI := (halfEdgeGroup (G:=G) tree o e b).toGroup
      letI := halfWallAction tree o m mark e E safe b
      letI := halfPointAction tree o e safe b
      SingleRepresentativePort m (r (right b)) (D (right b)) sign
        (halfEdgeGroup (G:=G) tree o e b).subtype (halfEdgeRepresentative tree o e b).snd := by
    let _ := (halfEdgeGroup (G:=G) tree o e b).toGroup
    let _ := halfWallAction tree o m mark e E safe b
    let _ := halfPointAction tree o e safe b
    let j : J := .inr ()
    let a := halfEdgeRepresentative tree o e b
    let F (j' : J) := SingleRepresentativePort m (rep j')
      (nativeHalfChart tree o m mark e E safe B Q near C hyp j') sign
      (edgeGroup G a.fst a.snd).subtype a.snd
    change F (q.symm (q j))
    have port : F j := midpointHalfPort tree o m C hyp mark e E safe B Q near b
    exact (q.symm_apply_apply j).symm ▸ port
  obtain ⟨seed,disc,family,small,included⟩ := proper_dual_of_native_half_edge_ports tree o safe m C hyp e one Q near
    almost r reads D left right sign ⟨(1 : H)⟩
    (halfWallAction tree o m mark e E safe) (halfPointAction tree o e safe) first last
  exact ⟨seed,disc,family,small,original_transverse_traces_occur tree o moves e.fst included⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.original_tree_has_proper_principal_dual
