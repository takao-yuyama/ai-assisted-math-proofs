import WellNestedWordProblem.MalnormalSpecialQuotients.NativeOrientedWallFamily
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalWallStabilizerGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.WallCutSupportOrbits
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! Occupied native walls of a compact special model give
finitely many quasiconvex wall orbits and proper separation
on the marked group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G S L V : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L→L→Prop} {ev : S→G} (X : Local E V) (o : V) (e : G≃*loops X o)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTMarkedNativeWallBanks : MulAction (loops X o) (sites X o) := Development.deck X o

@[instance_reducible] def markedNativeWallAction : MulAction G (NativeCarrierWall X o) :=
  letI := nativeCarrierWallAction X o
  MulAction.compHom _ e.toMonoidHom

def markedNativeWallSide (w : NativeCarrierWall X o) (x : G) : Bool :=
  nativeCarrierSign X o w (orbitPoint X o e x)

omit [Fintype L] [Finite V] in
theorem marked_native_wall_side_equivariant (ir : ∀ a,¬E a a) (g : G) w x :
    letI := markedNativeWallAction X o e
    markedNativeWallSide X o e (g • w) (g*x)=markedNativeWallSide X o e w x := by
  have read : orbitPoint X o e (g*x)=e g • orbitPoint X o e x := Subtype.ext (map_mul (inclusion X o e) g x)
  unfold markedNativeWallSide
  rw [read]
  exact native_carrier_sign_natural X o ir (e g) w (orbitPoint X o e x)

theorem marked_native_wall_orbit_bank (ir : ∀ a,¬E a a) :
    letI := markedNativeWallAction X o e
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (NativeCarrierWall X o)) := by
  classical
  let _ := nativeCarrierWallAction X o
  let _ := markedNativeWallAction X o e
  obtain ⟨R,s,_,close⟩ := selection X o e
  let root := orbitPoint X o e 1
  have around (x : sites X o) (_ : x∈Set.univ) :
      ∃ h∈MulAction.stabilizer (loops X o) (Set.univ : Set (sites X o)),
        (metric X o).d x (h • root)≤R := by
    refine ⟨e (s x),by change e (s x) • (Set.univ : Set (sites X o))=Set.univ; simp,?_⟩
    have eq : e (s x) • root=orbitPoint X o e (s x) := by
      apply Subtype.ext
      change (e (s x)).val*(e (1 : G)).val=(e (s x)).val
      rw [map_one]
      exact mul_one _
    rw [eq]
    exact close x
  obtain ⟨F,cover⟩ := finitely_many_incident_wall_orbits X o Set.univ
    (fun _ _ _ _ _ _=>Set.mem_univ _) ir root R around
  let I := {w : F // wallCuts (X:=X) (o:=o) w.val Set.univ}
  let rep (i : I) : NativeCarrierWall X o := ⟨i.val.val,i.property⟩
  refine ⟨I,inferInstance,rep,?_⟩
  ext w
  constructor
  · exact fun _=>Set.mem_univ _
  · intro _
    obtain ⟨k,_,near⟩ := cover w.val w.property
    let i : I := ⟨⟨(k • w).val,near⟩,(k • w).property⟩
    let h : G := e.symm k⁻¹
    have read : e h=k⁻¹ := e.apply_symm_apply _
    have hit : h • rep i=w := by
      change e h • (k • w)=w
      rw [read,inv_smul_smul]
    exact ⟨i,⟨h,Subgroup.mem_top _⟩,hit⟩

theorem marked_native_wall_separation_proper (m : Marking ev) (ir : ∀ a,¬E a a) (R : ℕ) :
    {g : G | (physicalSeparators (markedNativeWallSide X o e) 1 g).ncard≤R}.Finite := by
  classical
  obtain ⟨B,proper⟩ := orbit_proper X o e m R
  apply (MullerSchupp.Treewidth.finiteBall m 1 B).toFinset.finite_toSet.subset
  intro g hg
  have h : (physicalSeparators (nativeCarrierSign X o) (orbitPoint X o e 1) (orbitPoint X o e g)).ncard≤R := hg
  rw [native_carrier_separator_count] at h
  have near := (native_artin_separators_dominate_distance ir (orbitPoint X o e 1).val
    (orbitPoint X o e g).val).trans h
  exact List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 g B (proper 1 g near))

theorem marked_native_wall_stabilizer_quasiconvex (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (ir : ∀ a,¬E a a) (w : NativeCarrierWall X o) :
    letI := markedNativeWallAction X o e
    ∃ R,IsQuasiconvex m (MulAction.stabilizer G w) R := by
  let _ := markedNativeWallAction X o e
  obtain ⟨root,_,origin⟩ := wall_cuts_has_origin X o
    (A:=Set.univ) (fun _ _ _ _ _ _=>Set.mem_univ _) w.val (ir w.val.1) w.property
  have read : (QuotientGroup.mk root.val : Index E w.val.1)=w.val.2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp origin).2
  have eq : MulAction.stabilizer G w=
      (MulAction.stabilizer (loops X o) w.val).comap e.toMonoidHom := by
    ext g
    exact (show (g • w=w) ↔ ((g • w).val=w.val) from Subtype.val_injective.eq_iff.symm)
  rw [eq]
  exact physical_wall_stabilizer_quasiconvex X o e m C hyp w.val.1 w.val.2 root read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_native_wall_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_native_wall_separation_proper
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_native_wall_stabilizer_quasiconvex
