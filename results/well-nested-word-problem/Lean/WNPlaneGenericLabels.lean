import WNPlaneOrientedCosets
import WNPlaneIndexEvaluation

/-! Moving a projection or a signed axis through a partial product
gives a label. Equality of two such labels is a finite union of point
or oriented coset tests on the relative partial product. -/
namespace WNPlane.EvaluationProduct
open VirtualCentralizer OrientedCosets
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T R X:Type} [Group F] [Group G]

abbrev Raw (A:Axes.System G) (f:I→F→*G) := Moving f ⊕ (A.Dir × Bool)
abbrev Label (F G:Type) [Group F] [Group G] := (F→*G) ⊕ G

def signedAxis (A:Axes.System G) (p:A.Dir×Bool) := if p.2 then (A.axis p.1)⁻¹ else A.axis p.1

def rawValue (A:Axes.System G) (f:I→F→*G) : Raw A f→Label F G
  | .inl g => .inl g.val
  | .inr p => .inr (signedAxis A p)

def carry (c:G) : Label F G→Label F G := Sum.map (twist c) (Axes.push c)

theorem carry_mul (c b:G) (z:Label F G) : carry c (carry b z)=carry (c*b) z := by
  cases z with
  | inl g => exact congrArg Sum.inl (twist_mul c b g)
  | inr t => exact congrArg Sum.inr (Axes.push_push c b t)

@[simp] theorem carry_one (z:Label F G) : carry 1 z=z := by
  cases z with
  | inl g => apply congrArg Sum.inl; ext x; simp
  | inr a => exact congrArg Sum.inr (Axes.push_one a)

theorem carry_eq (c b:G) (z v:Label F G) : carry c z=carry b v ↔ z=carry (c⁻¹*b) v := by
  constructor
  · intro e
    have eq := congrArg (carry (F:=F) c⁻¹) e
    simpa only [carry_mul,inv_mul_cancel,carry_one] using eq
  · intro e; rw [e,carry_mul,mul_inv_cancel_left]

theorem tests_for [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G) (A:Axes.System G) (f:I→F→*G)
    (s t:Raw A f) : ∃ts:List (WellNestedWordProblem.EndpointCover.Test (Line A) G),∀h:G,
    rawValue A f s=carry h (rawValue A f t) ↔ ∃p∈ts,p.holds Subtype.val h := by
  classical
  cases s with
  | inl a =>
    cases t with
    | inr b => exact ⟨[],by simp [rawValue,carry]⟩
    | inl b =>
      obtain ⟨i,hi,c,bc⟩ := b.property
      have big : ¬Group.IsVirtuallyCyclic b.val.range := bc ▸ large_twist c _ hi
      let S := {h:G | ∀x:F,h*b.val x*h⁻¹=a.val x}
      have fin : S.Finite := finite_transporters tf m wp vc b.val a.val big
      refine ⟨fin.toFinset.toList.map .point,?_⟩
      intro h
      change Sum.inl a.val=Sum.inl (twist h b.val) ↔ _
      simp only [Sum.inl.injEq,List.mem_map,Finset.mem_toList,fin.mem_toFinset,exists_exists_and_eq_and]
      constructor
      · intro e
        exact ⟨h,(fun x => (DFunLike.congr_fun e x).symm),rfl⟩
      · rintro ⟨k,hk,e⟩
        change h=k at e; subst h
        exact MonoidHom.ext (fun x => (hk x).symm)
  | inr a =>
    cases t with
    | inl b => exact ⟨[],by simp [rawValue,carry]⟩
    | inr b =>
      let target := if b.2 then (signedAxis A a)⁻¹ else signedAxis A a
      have eq (h:G) : rawValue A f (.inr a)=carry h (rawValue A f (.inr b)) ↔ Axes.push h (A.axis b.1)=target := by
        obtain ⟨d,bit⟩ := b
        cases bit with
        | false =>
          change Sum.inr (signedAxis A a)=Sum.inr (Axes.push h (A.axis d)) ↔ Axes.push h (A.axis d)=signedAxis A a
          rw [Sum.inr.injEq,eq_comm]
        | true =>
          change Sum.inr (signedAxis A a)=Sum.inr (Axes.push h (A.axis d)⁻¹) ↔ Axes.push h (A.axis d)=(signedAxis A a)⁻¹
          rw [Sum.inr.injEq,show Axes.push h (A.axis d)⁻¹=(Axes.push h (A.axis d))⁻¹ from map_inv _ _]
          constructor
          · intro e; simpa using (congrArg Inv.inv e).symm
          · intro e; rw [e,inv_inv]
      rcases oriented_test A b.1 target with empty|⟨l,one⟩
      · refine ⟨[],fun h => (eq h).trans ?_⟩
        have no (e:Axes.push h (A.axis b.1)=target) : False := (show h∈(∅:Set G) from empty ▸ e).elim
        exact ⟨fun e => False.elim (no e),fun ⟨_,mem,_⟩ => False.elim (List.not_mem_nil mem)⟩
      · refine ⟨[.line l],fun h => (eq h).trans ?_⟩
        change h∈{x:G | Axes.push x (A.axis b.1)=target} ↔ _
        rw [one]; simp [WellNestedWordProblem.EndpointCover.Test.holds]

#print axioms tests_for
end WNPlane.EvaluationProduct
