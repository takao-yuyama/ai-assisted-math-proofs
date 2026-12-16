import WNPlaneCoherentAxes
import WNPlaneVirtualCentralizer
import WNPlaneCyclicIndex

/-! Distinct commensurators have finite intersection once they are
virtually cyclic. Conjugators taking a fixed large projection to
another given map then form a finite set. -/
namespace WNPlane.VirtualCentralizer
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG ShortCoset
attribute [local instance] WNPlane.projectInstance
variable {F G T:Type} [Group F] [Group G]

theorem finite_vc_torsion (X:Type) [Group X] [Group.IsVirtuallyCyclic X] (tor:IsMulTorsion X) : Finite X := by
  obtain ⟨C,cyc,ci⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex X
  obtain ⟨a,gen⟩ := cyc
  obtain ⟨n,pos,eq⟩ := (tor (a:X)).exists_pow_eq_one
  have live : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext eq⟩
  have order := orderOf_eq_card_of_forall_mem_zpowers gen
  exact (Subgroup.finite_iff_finite_and_finiteIndex C).mpr
    ⟨Nat.finite_of_card_ne_zero (order ▸ live.orderOf_pos.ne'),ci⟩

def VCCommensurators (G:Type) [Group G] := ∀a:G,InfiniteOrder a→Group.IsVirtuallyCyclic (commensuratorSubgroup a)

theorem finite_inter (lines:MullerSchupp.ParentCosets.LocalLines G) (vc:VCCommensurators G)
    (a b:G) (ia:InfiniteOrder a) (ib:InfiniteOrder b) (apart:¬Related a b) :
    Finite (commensuratorSubgroup a ⊓ commensuratorSubgroup b:Subgroup G) := by
  let H := commensuratorSubgroup a ⊓ commensuratorSubgroup b
  have le : H≤commensuratorSubgroup a := inf_le_left
  let _ := vc a ia
  let _ := Group.IsVirtuallyCyclic.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  apply finite_vc_torsion H
  intro x
  by_contra no
  have live : InfiniteOrder (x:G) := (MapDirections.infinite_iff _).mpr (fun fin => no (by
    obtain ⟨n,pos,eq⟩ := fin.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext eq⟩))
  exact apart (MullerSchupp.ParentCosets.related_trans (lines ia x.property.1 live) (MullerSchupp.ParentCosets.related_symm (lines ib x.property.2 live)))

theorem finite_virtual_centralizer [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G) (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) :
    Finite (V f) := by
  obtain ⟨v,hv⟩ := MapDirections.infinite_value tf m wp f large
  have inf := (MapDirections.infinite_iff _).mpr hv
  obtain ⟨t,move⟩ := MapDirections.moves_direction tf m wp f large (f v) inf
  let y := t*v*t⁻¹
  have e : f y=MullerSchupp.ParentCosets.conj (f t) (f v) := MapDirections.map_conj f t v
  let H := commensuratorSubgroup (f v) ⊓ commensuratorSubgroup (f y)
  let _ : Finite H := finite_inter (TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)) vc (f v) (f y)
    inf (e ▸ MullerSchupp.ParentCosets.infinite_conj _ inf) (e ▸ move)
  have le : V f≤H := le_inf (contained f v) (contained f y)
  exact Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

theorem finite_transporters [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G) (f g:F→*G)
    (large:¬Group.IsVirtuallyCyclic f.range) : {c:G | ∀x:F,c*f x*c⁻¹=g x}.Finite := by
  classical
  let S := {c:G | ∀x:F,c*f x*c⁻¹=g x}
  by_cases empty:S=∅
  · rw [show {c:G | ∀x:F,c*f x*c⁻¹=g x}=S from rfl,empty]; exact Set.finite_empty
  obtain ⟨b,hb⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have _ := finite_virtual_centralizer tf m wp vc f large
  have delta (c:S) : b⁻¹*c.val∈V f := by
    refine ⟨⊤,inferInstance,?_⟩
    intro x _
    have e := (c.property x).trans (hb x).symm
    change (b⁻¹*c.val)*f x=f x*(b⁻¹*c.val)
    calc (b⁻¹*c.val)*f x=b⁻¹*(c.val*f x*c.val⁻¹)*c.val := by group
         _=f x*(b⁻¹*c.val) := by rw [e]; group
  let h (c:S) : V f := ⟨b⁻¹*c.val,delta c⟩
  let _ : Finite S := Finite.of_injective h (by intro x y eq; exact Subtype.ext (mul_left_cancel (congrArg Subtype.val eq)))
  exact Set.toFinite S

#print axioms finite_transporters
end WNPlane.VirtualCentralizer
