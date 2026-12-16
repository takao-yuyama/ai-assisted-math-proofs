import WellNestedWordProblem.MalnormalSpecialQuotients.NativeMarkedEdgeExtensions
import WellNestedWordProblem.MalnormalSpecialQuotients.ProtectedWallSeparability
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity

/-! Reading an extended native cut on the marked vertex group preserves
its exact edge signs and makes its change set uniformly close to its
quasiconvex stabilizing subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.SquarePaths
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L U T : Type} [GroupLaw G] [Fintype L] [Finite U] {E : L→L→Prop} {ev : T→G}
variable (X : Local E U) (o : U) (e : G≃*loops X o) (m : Marking ev)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTMarkedNativeCutSupport : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoops_wNMSQTMarkedNativeCutSupport : MulAction (loops X o) (Artin E) where
  smul h x := h.val*x
  one_smul x := one_mul x
  mul_smul g h x := mul_assoc g.val h.val x

omit [Fintype L] [Finite U] in
private theorem lift_carrier_orbit_bank (K : Subgroup (loops X o)) {A : Set (Artin E)}
    (inside : A⊆sites X o) (bank : HasOrbitBank K A) :
    HasOrbitBank K ((Subtype.val : sites X o→Artin E) ⁻¹' A) := by
  obtain ⟨I,finite,u,read⟩ := bank
  have atU (i : I) : u i∈A := by
    rw [←read]
    exact ⟨i,1,one_smul _ _⟩
  refine ⟨I,finite,fun i=>⟨u i,inside (atU i)⟩,?_⟩
  ext x
  constructor
  · rintro ⟨i,g,rfl⟩
    change g.val.val*u i∈A
    rw [←read]
    exact ⟨i,g,rfl⟩
  · intro hx
    change x.val∈A at hx
    obtain ⟨i,g,eq⟩ := read.symm ▸ hx
    exact ⟨i,g,Subtype.ext eq⟩

set_option maxHeartbeats 900000 in
theorem marked_cut_near_native_carrier_group
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (K : Subgroup (loops X o)) {A : Set (Artin E)}
    (root : (1 : Artin E)∈A) (inside : A⊆sites X o) (convex : ArtinHull.Convex A)
    (bank : HasOrbitBank K A) (cut : sites X o→Bool)
    (apart : ∀ x y : sites X o, Step E x.val y.val → x.val∉A → y.val∉A → cut x=cut y)
    (keeps : ∀ k∈K,∀ x y : sites X o,y.val=k.val*x.val → cut y=cut x) :
    let H := K.comap e.toMonoidHom
    let sign : G→Bool := cut ∘ orbitPoint X o e
    (∃ Q,IsQuasiconvex m H Q) ∧ (∀ h∈H,∀ x,sign (h*x)=sign x) ∧
      ∃ R : ℕ,∀ x y,(wordDistance m).d x y≤1 →
        ¬Walls.NearSet (wordDistance m) R x (H : Set G) →
        ¬Walls.NearSet (wordDistance m) R y (H : Set G) → sign x=sign y := by
  classical
  let H := K.comap e.toMonoidHom
  let sign : G→Bool := cut ∘ orbitPoint X o e
  let D := metric X o
  let S := (Subtype.val : sites X o→Artin E) ⁻¹' A
  have convexS : GateBridge.Convex D S := by
    intro x hx y hy z interval
    exact convex _ hx _ hy _ interval
  have live : S.Nonempty := ⟨baseSite X o,root⟩
  obtain ⟨J,geo,_⟩ := marked_orbits X o e m C hyp
  have bankS := lift_carrier_orbit_bank X o K inside bank
  have movement (h : G) (hh : h∈H) (x : G) : sign (h*x)=sign x :=
    keeps (e h) hh _ _ (map_mul (inclusion X o e) h x)
  refine ⟨native_carrier_group_quasiconvex X o e m C J hyp geo S convexS live K bankS,movement,?_⟩
  obtain ⟨I,fin,u,read⟩ := bankS
  let _ : Finite I := fin
  let _ : Fintype I := Fintype.ofFinite I
  let B := Finset.univ.sup (fun i : I=>D.d (u i) (baseSite X o))
  have close (z : sites X o) (hz : z∈S) : ∃ h∈H,D.d z (orbitPoint X o e h)≤B := by
    change z∈(Subtype.val : sites X o→Artin E) ⁻¹' A at hz
    obtain ⟨i,k,eq⟩ := read.symm ▸ hz
    let h := e.symm k.val
    have value : e h=k.val := e.apply_symm_apply _
    have eq' : z=e h • u i := eq.symm.trans (congrArg (· • u i) value.symm)
    have base : orbitPoint X o e h=e h • baseSite X o := Subtype.ext (mul_one _).symm
    have dist : D.d (e h • u i) (e h • baseSite X o)=D.d (u i) (baseSite X o) :=
      ArtinHull.translate_dist (e h).val _ _
    exact ⟨h,show e h∈K from value.symm ▸ k.property,
      (by rw [eq',base,dist]; exact Finset.le_sup (f:=fun i : I=>D.d (u i) (baseSite X o)) (Finset.mem_univ i))⟩
  obtain ⟨L,lip⟩ := orbit_lip X o e m
  obtain ⟨R,proper⟩ := orbit_proper X o e m (L+B)
  refine ⟨R,?_⟩
  intro x y step away _
  obtain ⟨p,first,last,len⟩ := geodesic X o (orbitPoint X o e x) (orbitPoint X o e y)
  have bound : p.n≤L := len.trans_le ((lip x y).trans (by simpa only [mul_one] using Nat.mul_le_mul_left L step))
  have misses (i : ℕ) (hi : i≤p.n) : (p.v i).val∉A := by
    intro touch
    obtain ⟨h,hh,near⟩ := close (p.v i) touch
    apply away
    refine ⟨h,hh,proper x h ?_⟩
    have ahead := p.from_first i hi
    rw [first] at ahead
    exact (D.triangle (orbitPoint X o e x) (p.v i) (orbitPoint X o e h)).trans (Nat.add_le_add (ahead.le.trans (hi.trans bound)) near)
  have constant (i : ℕ) (hi : i≤p.n) : cut (p.v 0)=cut (p.v i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have less : i≤p.n := by omega
      have d : D.d (p.v i) (p.v (i+1))=1 := by rw [p.iso i (i+1) (by omega) hi];omega
      have e : Step E (p.v i).val (p.v (i+1)).val := by
        obtain ⟨a,f,⟨l,r⟩|⟨l,r⟩⟩ := developed_metric_unit_is_native_edge d
        · exact ⟨(a,true),l ▸ r ▸ f.advance⟩
        · exact step_symm E ⟨(a,true),l ▸ r ▸ f.advance⟩
      exact (ih less).trans (apart _ _ e (misses i less) (misses (i+1) hi))
  have same := constant p.n le_rfl
  change cut p.first=cut p.last at same
  rw [first,last] at same
  exact same

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_cut_near_native_carrier_group
