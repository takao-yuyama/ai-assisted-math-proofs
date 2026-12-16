import WellNestedWordProblem.MalnormalSpecialQuotients.ActualImageAction
import WellNestedWordProblem.MalnormalSpecialQuotients.FullyElliptic

/-! All the splittings in a finite fully peripheral-elliptic
quasiconvex hierarchy survive the same sufficiently long filling.
The action at a node belongs to its actual subgroup image in the
ambient quotient. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I J:Type} [GroupLaw G] {ev:T→G} {m:Marking ev} {P:I→Subgroup G} {H:J→Subgroup G}

def EllipticAt (P:I→Subgroup G) (L:Subgroup G) (V:Type) [MulAction L V] : Prop :=
  ∀i (x:G),(∀n:P i,x*n.val*x⁻¹∈L) → ∃v:V,∀(n:P i) (h:L),h.val=x*n.val*x⁻¹ → h•v=v

theorem hierarchy_splittings [Fintype I] [Fintype J] (C Q S:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,IsQuasiconvex m (P i) Q) (qh:∀j,IsQuasiconvex m (H j) S)
    (am:∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i)
    (V:J→Type) [∀j,MulAction (H j) (V j)] (X:∀j,SimpleGraph (V j)) (o:∀j,V j)
    (tree:∀j,(X j).IsTree) (mv:∀j,∀g:H j,∀{x y},(X j).Adj x y→(X j).Adj (g•x) (g•y))
    (safe:∀j,WithoutInversions (H j) (X j)) (full:∀j,Full P (H j))
    (ell:∀j,EllipticAt P (H j) (V j)) :
    ∃d:Nat,∀{N:(i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      let R:=Subgroup.normalClosure (relations P N)
      let π:=QuotientGroup.mk' R
      ∀j,(π.subgroupMap (H j)).ker=Subgroup.normalClosure (inducedRelations P N (H j)) ∧
        SplittingImage (π.subgroupMap (H j)) (X j) := by
  obtain ⟨d,depth⟩ := compatible_kernel_depth C Q S hyp qc qh am
  refine ⟨d,?_⟩
  intro N norm deep R π j
  let ρ := π.subgroupMap (H j)
  have kern : ρ.ker=Subgroup.normalClosure (inducedRelations P N (H j)) := by
    rw [←depth norm deep (fun a i x live n _=>full a i x live n) j]
    ext h
    exact (show (ρ h=1) ↔ h.val∈R from (Subtype.ext_iff).trans (QuotientGroup.eq_one_iff h.val))
  refine ⟨kern,splitting_image ρ (π.subgroupMap_surjective (H j)) (tree j) (o j) (mv j) (safe j) ?_⟩
  rw [kern]
  apply elliptic_closure
  rintro h ⟨i,x,live,n,_,eq⟩
  obtain ⟨v,p⟩ := ell j i x (full j i x live)
  exact ⟨v,p n h eq⟩

#print axioms hierarchy_splittings
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

