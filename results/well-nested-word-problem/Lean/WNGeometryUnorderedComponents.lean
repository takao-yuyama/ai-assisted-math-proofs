import WNGeometryOtherComponents
import WNGeometryOrbitStep

/-! Paths allow two names for a single unordered pole pair.  Distinct
components are confined to individual complementary domains. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {Y I:Type} [TopologicalSpace Y] [LocallyConnectedSpace Y] [T1Space Y]
variable (P:I→PoleCut Y)

def sameOrLinked (i j:I):Prop:=(P i).points=(P j).points ∨ (P i).Linked (P j)

theorem oriented_component_path {u v:I} (p:Relation.EqvGen (sameOrLinked P) u v):
    Relation.ReflTransGen (sameOrLinked P) u v:=by
  have reverse {a b:I} (s:Relation.ReflTransGen (sameOrLinked P) a b):
      Relation.ReflTransGen (sameOrLinked P) b a:=by
    induction s with
    | refl => exact .refl
    | tail _ last ih =>
      apply Relation.ReflTransGen.head _ ih
      exact last.elim (fun eq=>Or.inl eq.symm) (fun l=>Or.inr (PoleCut.linked_symm l))
  induction p with
  | rel _ _ hit => exact .single hit
  | refl => exact .refl
  | symm _ _ _ ih => exact reverse ih
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem unordered_pairwise (i:I):
    PairwiseCuts {z | ∃j,Relation.EqvGen (sameOrLinked P) i j ∧ z∈(P j).points}:=by
  have extend {u v:I} (r:Relation.ReflTransGen (sameOrLinked P) u v):
      ∃S:Set Y,(P u).points⊆S ∧ (P v).points⊆S ∧ PairwiseCuts S ∧ ∀z∈S,IsPreconnected ({z}:Set Y)ᶜ:=by
    induction r with
    | refl => exact ⟨_,Subset.rfl,Subset.rfl,(P u).pointwise,fun z h=>((P u).reorder h).choose_spec.2.2.1⟩
    | @tail a b _ step ih =>
      obtain ⟨S,us,aS,cuts,nc⟩:=ih
      rcases step with eq|hit
      · exact ⟨S,us,eq ▸ aS,cuts,nc⟩
      · have ap:(P a).p∈(P a).points:=by simp [PoleCut.points]
        have aq:(P a).q∈(P a).points:=by simp [PoleCut.points]
        refine ⟨S∪(P b).points,us.trans subset_union_left,subset_union_right,
          add_crossing_pair (P b) S cuts nc (aS ap) (aS aq) (disjoint_left.mp hit.1 ap) (disjoint_left.mp hit.1 aq) hit.2,?_⟩
        intro z h; exact h.elim (nc z) (fun e=>((P b).reorder e).choose_spec.2.2.1)
  rintro x ⟨j,jp,mem⟩ y ⟨k,kp,inside⟩ diff
  obtain ⟨S,hj,hk,good,_⟩:=extend (oriented_component_path P (.trans _ _ _ (.symm _ _ jp) kp))
  exact good x (hj mem) y (hk inside) diff

theorem unordered_component_other_side (i a:I)
    (apart:∀j,Relation.EqvGen (sameOrLinked P) i j → Disjoint (P j).points (P a).points)
    (outside:¬Relation.EqvGen (sameOrLinked P) i a):
    {z | ∃j,Relation.EqvGen (sameOrLinked P) i j ∧ z∈(P j).points}⊆connectedComponentIn (P a).pointsᶜ (P i).p:=by
  classical
  let Y':=(P a).pointsᶜ
  let C (j:I):=connectedComponentIn Y' (P j).p
  have eqv {u v:I} (r:Relation.ReflTransGen (sameOrLinked P) u v):Relation.EqvGen (sameOrLinked P) u v:=by
    induction r with
    | refl => exact .refl _
    | @tail _ _ _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
  have living (j:I) (path:Relation.ReflTransGen (sameOrLinked P) i j):(P j).points⊆C j:=by
    have sep:=apart j (eqv path)
    have jp:(P j).p∈Y':=disjoint_left.mp sep (by simp [PoleCut.points])
    have jq:(P j).q∈C j:=by
      by_contra missing
      exact outside (.trans _ _ _ (eqv path) (.rel _ _ (Or.inr ⟨sep,missing⟩)))
    intro z hz; exact (show z=(P j).p ∨ z=(P j).q from hz).elim (fun e=>e.symm ▸ mem_connectedComponentIn jp) (fun e=>e.symm ▸ jq)
  have same {j:I} (r:Relation.ReflTransGen (sameOrLinked P) i j):C i=C j:=by
    induction r with
    | refl => rfl
    | @tail u v path step ih =>
      have pp:(P u).p∈(P u).points:=by simp [PoleCut.points]
      have first:(P u).p∈C i:=ih.symm ▸ living u path pp
      have next:=living v (.tail path step)
      rcases step with e|link
      · have second:(P u).p∈C v:=next (e ▸ pp)
        exact (connectedComponentIn_eq first).trans (connectedComponentIn_eq second).symm
      · by_contra! diff
        have dis:Disjoint (C i) (C v):=disjoint_left.mpr (fun z l h=>diff ((connectedComponentIn_eq l).trans (connectedComponentIn_eq h).symm))
        have incl:C i⊆(P v).pointsᶜ:=fun z h mem=>disjoint_left.mp dis h (next mem)
        have last:(P u).q∈C i:=ih.symm ▸ living u path (by simp [PoleCut.points])
        exact link.2 (isPreconnected_connectedComponentIn.subset_connectedComponentIn first incl last)
  rintro z ⟨j,walk,h⟩; have r:=oriented_component_path P walk
  change z∈C i; rw [same r]; exact living j r h

variable {F:Type} [Group F] (α:F→*Y≃ₜY)
omit [LocallyConnectedSpace Y] [T1Space Y] in
theorem pairStep_unordered (A:PoleCut Y):
    pairStep α A.p A.q=sameOrLinked (fun k=>A.map (α k)):=by
  funext i j; apply propext
  change (_=_ ∨ _) ↔ (_=_ ∨ _)
  have shape (k:F):(A.map (α k)).points=orbitPoints α A.p A.q k:=A.map_points _
  simp only [shape,PoleCut.Linked,show (A.map (α i)).q=α i A.q from rfl,show (A.map (α i)).p=α i A.p from rfl]
  constructor <;> rintro (eq|⟨dis,split⟩)
  · exact Or.inl eq
  · exact Or.inr ⟨dis.symm,split⟩
  · exact Or.inl eq
  · exact Or.inr ⟨dis.symm,split⟩

#print axioms unordered_pairwise
#print axioms unordered_component_other_side
end WellNestedWordProblem.Geometry.RayBoundary
