import WellNestedWordProblem.MalnormalSpecialQuotients.CommonEdgeCutBank
import WellNestedWordProblem.MalnormalSpecialQuotients.WallFrameFromOrbitBank

/-! Add all incident wall banks to a proper vertex bank. The
disjoint index set keeps every incident wall available in the
principal dual, with its original cut on the distinguished slice. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T I J : Type} [GroupLaw G] {ev : T→G} {m : Marking ev}

abbrev MarkedCutBank.Walls (B : MarkedCutBank m I) := CosetWall B.stabilizing

def MarkedCutBank.wallSide (B : MarkedCutBank m I) : B.Walls→G→Bool :=
  letI := groupPointAction G
  cosetWallSide B.stabilizing B.sign B.stable

def MarkedCutBank.sum (B : MarkedCutBank m I) (C : MarkedCutBank m J) : MarkedCutBank m (I⊕J) where
  stabilizing := Sum.elim B.stabilizing C.stabilizing
  sign := Sum.elim B.sign C.sign
  support := Sum.elim B.support C.support
  quasiconvex := fun i=>i.casesOn B.quasiconvex C.quasiconvex
  bank := fun i=>i.casesOn B.bank C.bank
  stable := fun i=>i.casesOn B.stable C.stable
  constant := fun i=>i.casesOn B.constant C.constant

def MarkedCutBank.sumInl (B : MarkedCutBank m I) (C : MarkedCutBank m J) : B.Walls ↪ (B.sum C).Walls where
  toFun w := ⟨.inl w.1,w.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h : i=j := Sum.inl.inj (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.ext_iff.mp eq).2)

def MarkedCutBank.sumInr (B : MarkedCutBank m I) (C : MarkedCutBank m J) : C.Walls ↪ (B.sum C).Walls where
  toFun w := ⟨.inr w.1,w.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h : i=j := Sum.inr.inj (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.ext_iff.mp eq).2)

theorem MarkedCutBank.sum_left_reads (B : MarkedCutBank m I) (C : MarkedCutBank m J) (w : B.Walls) (g : G) :
    (B.sum C).wallSide (B.sumInl C w) g=B.wallSide w g := by
  obtain ⟨i,q⟩ := w
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  rfl

theorem MarkedCutBank.sum_right_reads (B : MarkedCutBank m I) (C : MarkedCutBank m J) (w : C.Walls) (g : G) :
    (B.sum C).wallSide (B.sumInr C w) g=C.wallSide w g := by
  obtain ⟨i,q⟩ := w
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  rfl

theorem MarkedCutBank.sum_left_moves (B : MarkedCutBank m I) (C : MarkedCutBank m J) (g : G) (w : B.Walls) :
    letI := cosetWallAction B.stabilizing
    letI := cosetWallAction (B.sum C).stabilizing
    B.sumInl C (g • w)=g • B.sumInl C w := by
  rfl

theorem MarkedCutBank.sum_right_moves (B : MarkedCutBank m I) (C : MarkedCutBank m J) (g : G) (w : C.Walls) :
    letI := cosetWallAction C.stabilizing
    letI := cosetWallAction (B.sum C).stabilizing
    B.sumInr C (g • w)=g • B.sumInr C w := by
  rfl

theorem MarkedCutBank.sum_proper [Finite I] [Finite J] (B : MarkedCutBank m I) (C : MarkedCutBank m J)
    (proper : ∀ r,{h : G | (physicalSeparators B.wallSide 1 h).ncard≤r}.Finite) :
    ∀ r,{h : G | (physicalSeparators (B.sum C).wallSide 1 h).ncard≤r}.Finite := by
  intro r
  apply (proper r).subset
  intro h bounded
  have into : B.sumInl C '' physicalSeparators B.wallSide 1 h ⊆
      physicalSeparators (B.sum C).wallSide 1 h := by
    rintro _ ⟨w,cross,rfl⟩
    change (B.sum C).wallSide (B.sumInl C w) 1≠(B.sum C).wallSide (B.sumInl C w) h
    change B.wallSide w 1≠B.wallSide w h at cross
    simpa only [sum_left_reads] using cross
  have count := Set.ncard_le_ncard into ((B.sum C).locally_finite 1 h)
  rw [Set.ncard_image_of_injective _ (B.sumInl C).injective] at count
  exact count.trans bounded

def MarkedCutBank.representative (B : MarkedCutBank m I) (i : I) : B.Walls := ⟨i,QuotientGroup.mk 1⟩

theorem MarkedCutBank.representative_stabilizer (B : MarkedCutBank m I) (i : I) :
    letI := cosetWallAction B.stabilizing
    MulAction.stabilizer G (B.representative i)=B.stabilizing i := by
  let _ := cosetWallAction B.stabilizing
  ext g
  change (⟨i,QuotientGroup.mk (g*1)⟩ : B.Walls)=⟨i,QuotientGroup.mk 1⟩ ↔ _
  rw [mul_one]
  constructor
  · intro eq
    have inK := QuotientGroup.eq.mp (eq_of_heq (Sigma.ext_iff.mp eq).2 :
      (QuotientGroup.mk g : G⧸B.stabilizing i)=QuotientGroup.mk 1)
    exact (B.stabilizing i).inv_mem_iff.mp (by simpa only [mul_one] using inK)
  · intro inc
    exact congrArg (Sigma.mk i) (QuotientGroup.eq.mpr
      (by simpa only [mul_one] using (B.stabilizing i).inv_mem inc))

def MarkedCutBank.representatives [Fintype I] (B : MarkedCutBank m I) : List B.Walls :=
  Finset.univ.toList.map B.representative

theorem MarkedCutBank.representatives_cover [Fintype I] (B : MarkedCutBank m I) :
    letI := cosetWallAction B.stabilizing
    ∀ w : B.Walls,∃ u∈B.representatives,∃ g : G,w=g • u := by
  let _ := cosetWallAction B.stabilizing
  rintro ⟨i,q⟩
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  refine ⟨B.representative i,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),rfl⟩,g,?_⟩
  exact congrArg (fun x : G=>(⟨i,QuotientGroup.mk x⟩ : B.Walls)) (mul_one g).symm

theorem MarkedCutBank.indexed_principal_dual [Fintype I] (B : MarkedCutBank m I)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (proper : ∀ r,{h : G | (physicalSeparators B.wallSide 1 h).ncard≤r}.Finite) :
    letI := WNPlane.projectLaw (G×WallFrame B.representatives)
    let trace (w : B.Walls) : Set (G×WallFrame B.representatives) :=
      {g | wallFrameSide B.representatives B.wallSide (w,1) g=true}
    ∃ seeds : List (Set (G×WallFrame B.representatives)),∃ _ : Discrete seeds,
      Nonempty (LocalFamily seeds) ∧ (∀ c : Finset (Orientation seeds),Good c→Finite (stabilizer c)) ∧
      (∀ w : B.Walls,trace w∈orbits seeds) ∧
      ∀ {w v : B.Walls},w≠v → trace w≠trace v ∧ trace w≠(trace v)ᶜ := by
  let _ := groupPointAction G
  let _ := cosetWallAction B.stabilizing
  apply proper_dual_realizes_indexed_wall_bank B.representatives B.wallSide m C hyp
    (coset_wall_side_equivariant B.stabilizing B.sign B.stable) B.locally_finite proper B.representatives_cover
  intro w inside
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
  rw [B.representative_stabilizer]
  exact B.quasiconvex i

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.MarkedCutBank.indexed_principal_dual
