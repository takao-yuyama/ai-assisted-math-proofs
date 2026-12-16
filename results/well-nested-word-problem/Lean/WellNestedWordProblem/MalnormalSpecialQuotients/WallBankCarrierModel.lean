import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedCarrierAmalgam
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalWallStabilizerGeometry

/-! The convex positive origin bank of a physical wall can be
amalgamated with a based boundary carrier in a finite cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L→L→Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}

def positiveWallBank (a : L) (c : Index E a) : Set (sites X o) :=
  {x | (QuotientGroup.mk x.val : Index E a)=c}

omit [Fintype L] [Finite V] in
theorem positive_wall_bank_convex (a : L) (c : Index E a) :
    Convex (metric X o) (positiveWallBank X o a c) :=
  fun x hx z hz y bt => CutLocal.link_coset_convex a c x.val hx z.val hz y.val bt

omit [Fintype L] [Finite V] in
theorem single_origin_controls_wall_bank (a : L) (c : Index E a) (g : loops X o) :
    letI := Development.deck X o
    ∀ x∈positiveWallBank X o a c,
      g • x∈positiveWallBank X o a c ↔ g • (⟨a,c⟩ : PhysicalWall E)=⟨a,c⟩ := by
  let _ := Development.deck X o
  intro x hx
  have read := deck_wall_at_origin X o g a x
  rw [show (⟨a,QuotientGroup.mk x.val⟩ : PhysicalWall E)=⟨a,c⟩ from congrArg (Sigma.mk a) hx] at read
  constructor
  · intro moved
    exact read.trans (congrArg (Sigma.mk a) moved)
  · intro fixed
    exact eq_of_heq (Sigma.mk.inj_iff.mp (read.symm.trans fixed)).2

omit [Fintype L] [Finite V] in
theorem wall_bank_stabilizer (a : L) (c : Index E a) (occupied : (positiveWallBank X o a c).Nonempty) :
    letI := markedDeckAction X o e
    MulAction.stabilizer G (positiveWallBank X o a c) =
      (MulAction.stabilizer (loops X o) (⟨a,c⟩ : PhysicalWall E)).comap e.toMonoidHom := by
  let _ := markedDeckAction X o e
  let _ := Development.deck X o
  let B := positiveWallBank X o a c
  let w : PhysicalWall E := ⟨a,c⟩
  ext g
  change g • B=B ↔ (e g) • w=w
  constructor
  · intro fixed
    obtain ⟨x,hx⟩ := occupied
    have inImage : g • x∈g • B := Set.smul_mem_smul_set hx
    have inside := (congrArg (fun S : Set (sites X o) => g • x∈S) fixed).mp inImage
    exact (single_origin_controls_wall_bank X o a c (e g) x hx).mp inside
  · intro fixed
    have inverse : (e g)⁻¹ • w=w :=
      (MulAction.stabilizer (loops X o) w).inv_mem (show e g∈MulAction.stabilizer (loops X o) w from fixed)
    have inv : (e g⁻¹) • w=w :=
      (congrArg (fun z : loops X o => z • w=w) (e.map_inv g).symm).mp inverse
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (single_origin_controls_wall_bank X o a c (e g) x hx).mpr fixed
    · intro x hx
      exact ⟨g⁻¹ • x,(single_origin_controls_wall_bank X o a c (e g⁻¹) x hx).mpr inv,
        smul_inv_smul g x⟩

omit [Fintype L] in
theorem wall_bank_cocompact (a : L) (c : Index E a) (root : sites X o)
    (inBank : root∈positiveWallBank X o a c) :
    letI := markedDeckAction X o e
    ∃ R : ℕ, ∀ x∈positiveWallBank X o a c,
      ∃ g∈MulAction.stabilizer G (positiveWallBank X o a c), (metric X o).d x (g • root)≤R := by
  classical
  let _ := markedDeckAction X o e
  let _ := Development.deck X o
  let D := metric X o
  let B := positiveWallBank X o a c
  let At := {v : V // ∃ x∈B, proj X o x=v}
  let _ : Fintype At := Fintype.ofFinite _
  have see (v : At) : ∃ x∈B, proj X o x=v.val := v.property
  choose p inside projects using see
  let R := (Finset.univ : Finset At).sup (fun v => D.d (p v) root)
  refine ⟨R,?_⟩
  intro x hx
  let v : At := ⟨proj X o x,x,hx,rfl⟩
  obtain ⟨k,lifts⟩ := (Development.deck_fibers X o x (p v)).mp (projects v).symm
  have moved : (e (e.symm k)) • p v=x := by rwa [e.apply_symm_apply]
  have fixed := (single_origin_controls_wall_bank X o a c (e (e.symm k)) (p v) (inside v)).mp
    (moved.symm ▸ hx)
  have member : e.symm k∈MulAction.stabilizer G B := by
    rw [wall_bank_stabilizer X o e a c ⟨root,inBank⟩]
    exact fixed
  refine ⟨e.symm k,member,?_⟩
  have iso := marked_deck_isometric X o e (e.symm k) (p v) root
  have move : e.symm k • p v=x := moved
  rw [move] at iso
  exact iso.trans_le (Finset.le_sup (f := fun v => D.d (p v) root) (Finset.mem_univ v))

theorem finite_based_model_for_wall_and_carrier
    (m : Marking ev) (B C : ℕ) (hyp : Rips.FourPoint (wordDistance m) B)
    (localHyp : Rips.FourPoint (metric X o) C)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cvA : Convex (metric X o) A)
    (a : L) (c : Index E a) (base : baseSite X o∈A∩positiveWallBank X o a c)
    (pA : sites X o) (R Q : ℕ) (given : FiniteIndexNormalSubgroup G) :
    letI := markedDeckAction X o e
    (∀ x∈A, ∃ h ∈ MulAction.stabilizer G A, (metric X o).d x (h • pA)≤R) →
    IsQuasiconvex m (MulAction.stabilizer G A) Q →
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      let A' := positiveWallBank X o a c
      let H := carrierJoin A A' N.toSubgroup
      letI := MulAction.compHom (sites X o) H.subtype
      let S := ⋃ t : Node (G := H) A A', carrier A A' t
      (incidence (G := H) A A').IsTree ∧
      ∃ P : Peripheral X, Finite P.W ∧ ∃ p : P.W, P.vertex p=o ∧
        loops P.Y p=H.map (inclusion X o e) ∧
        sites P.Y p=Subtype.val '' developedHull X o S ∧
        ∀ v∈developedHull X o S, ∃ w∈S, (metric X o).d v w≤Fintype.card L*(11*C) := by
  let _ := markedDeckAction X o e
  intro close qc
  let root := baseSite X o
  obtain ⟨R',nearB⟩ := wall_bank_cocompact X o e a c root base.2
  obtain ⟨Q',qcB⟩ := physical_wall_stabilizer_quasiconvex X o e m B hyp a c root base.2
  have actual : IsQuasiconvex m (MulAction.stabilizer G (positiveWallBank X o a c)) Q' := by
    rw [wall_bank_stabilizer X o e a c ⟨root,base.2⟩]
    exact qcB
  exact finite_based_model_for_carrier_amalgam X o e m B C hyp localHyp symm ir A
    (positiveWallBank X o a c) cvA (positive_wall_bank_convex X o a c) base pA root R R' Q Q'
    given close nearB qc actual

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_model_for_wall_and_carrier
