import WNGeometryAmalgamFiber
import WNPlaneCommensurator
import TALClassification

/-! Finite factor alphabets contain all common-subgroup elements.
Their context-free word problems give a simultaneous finite pool of node
values for every fiber corresponding to an element of the finite edge. -/
namespace WellNestedWordProblem.Geometry.AmalgamGrammar
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

theorem value_read (ev:T→G) (w:List T) : value ev w=read ev w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (ev a * ·) ih

omit [Group G] in
theorem lift_letters {X : Type} (v:X→G) (letters:List X) (w:List G) (ok:∀g∈w,g∈letters.map v) :
    ∃u:List X,u.map v=w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons g w ih =>
    obtain ⟨a,ha,e⟩ := List.mem_map.mp (ok g (by simp))
    obtain ⟨u,rfl⟩ := ih (fun x hx => ok x (by simp [hx]))
    exact ⟨a::u,by simp [e]⟩

theorem factor_pool (H D : Subgroup G) [Finite D] (sub:D≤H) {ev:T→H}
    (m:Marking ev) (vf:IsVirtuallyFree H) :
    ∃ alpha S : List G,(∀g∈alpha,g∈H) ∧ (∀d∈D,d∈alpha) ∧ (∀t,(ev t).val∈alpha) ∧
      ∀w:List G,(∀g∈w,g∈alpha) → value id w∈D → Tiled id S w := by
  classical
  let _ := Fintype.ofFinite D
  let ds := (Finset.univ : Finset D).toList
  have allD (d:D) : d∈ds := by simp [ds]
  let τ : T⊕D → H := Sum.elim ev (Subgroup.inclusion sub)
  let v (a:T⊕D) := (τ a).val
  let mt : Marking τ := {
    letters := m.letters.map Sum.inl++ds.map Sum.inr
    all := by rintro (t|d) <;> simp [m.all,allD]
    symmetric := by
      rintro (t|d)
      · obtain ⟨u,e⟩ := m.symmetric t; exact ⟨.inl u,e⟩
      · exact ⟨.inr d⁻¹,rfl⟩
    generates := by
      intro h
      obtain ⟨w,rfl⟩ := m.generates h
      refine ⟨w.map Sum.inl,?_⟩
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (ev a * ·) ih }
  have cf := (TreeAdjoiningLanguages.Classification.isTAL_iff_isContextFree mt).mp ((TreeAdjoiningLanguages.Classification.isTAL_iff_isVirtuallyFree mt).mpr vf)
  have agreed (w) : value v w=(read τ w).val := by
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (v a * ·) ih
  have ambient := MullerSchupp.CheckedPathLanguages.isContextFree_congr (L:=fun w => read τ w=1) (K:=fun w => value v w=1)
    (fun w => by rw [agreed]; exact ⟨fun e=>congrArg Subtype.val e,fun e=>Subtype.ext e⟩) cf
  obtain ⟨B,parse⟩ := of_isContextFree v 1 ambient
  let alpha := mt.letters.map v
  let pool := ds.flatMap fun d => popPool B d.val⁻¹
  refine ⟨alpha,pool,?_,?_,?_,?_⟩
  · rintro g hg; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg; exact (τ a).property
  · intro g hg; exact List.mem_map.mpr ⟨.inr ⟨g,hg⟩,mt.all _,rfl⟩
  · intro t; exact List.mem_map.mpr ⟨.inl t,mt.all _,rfl⟩
  · intro w allowed edge
    obtain ⟨u,eu⟩ := lift_letters v mt.letters w allowed
    let d : D := ⟨value id w,edge⟩
    let b : T⊕D := .inr d⁻¹
    have valMap : value v u=value id w := by simp [←eu,value]
    have close : value v (u++[b])=1 := by rw [value_append,value_single,valMap]; exact mul_inv_cancel _
    have deleted := (parse _ close).pop b u rfl
    have mapped := deleted.map v (fv:=id) (fun _=>rfl)
    rw [eu] at mapped
    exact mapped.mono (fun x hx => List.mem_flatMap.mpr ⟨d,allD d,hx⟩)

#print axioms factor_pool
end WellNestedWordProblem.Geometry.AmalgamGrammar
