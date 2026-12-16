import WNPlaneMapComparison
import WNNormalizerReduction

/-! The virtual centralizer of a finitely generated image is normalized
by that image. For a non-virtually-cyclic image it lies in two distinct
commensurators and is locally finite. -/
namespace WNPlane.VirtualCentralizer
open MullerSchupp.ParentCosets (Related InfiniteOrder E)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G]

def V (f : F→*G) : Subgroup G where
  carrier c := ∃H:Subgroup F,H.FiniteIndex ∧ ∀x∈H,Commute c (f x)
  one_mem' := ⟨⊤,inferInstance,fun _ _ => Commute.one_left _⟩
  inv_mem' := by rintro _ ⟨H,h,fixes⟩; exact ⟨H,h,fun x hx => (fixes x hx).inv_left⟩
  mul_mem' := by
    rintro a b ⟨H,hi,ha⟩ ⟨K,ki,hb⟩
    let _ := hi; let _ := ki
    exact ⟨H⊓K,inferInstance,fun x hx => (ha x hx.1).mul_left (hb x hx.2)⟩

theorem conjugated (f : F→*G) {c:G} (hc : c∈V f) (t:F) : (f t)*c*(f t)⁻¹ ∈ V f := by
  obtain ⟨H,hi,central⟩ := hc
  let _ := hi
  let pre := (MulAut.conj t⁻¹).toMonoidHom
  refine ⟨H.comap pre,inferInstance,?_⟩
  intro x hx
  have at_ := (central _ hx).map (MulAut.conj (f t)).toMonoidHom
  change Commute ((f t)*c*(f t)⁻¹) ((f t)*f (t⁻¹*x*(t⁻¹)⁻¹)*(f t)⁻¹) at at_
  simpa [mul_assoc] using at_

theorem normalizes (f:F→*G) : f.range ≤ Subgroup.normalizer (V f : Set G) := by
  rintro _ ⟨t,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro c
  refine ⟨fun h => conjugated f h t,fun hc => ?_⟩
  simpa [mul_assoc] using conjugated f hc t⁻¹

theorem contained (f:F→*G) (t:F) : V f ≤ ShortCoset.commensuratorSubgroup (f t) := by
  rintro c ⟨H,hi,central⟩
  obtain ⟨n,pos,_,mem⟩ := H.exists_pow_mem_of_index_ne_zero hi.index_ne_zero t
  have h := central _ mem; rw [map_pow] at h
  refine ⟨n,n,pos,pos,Or.inl ?_⟩
  rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project]
  change f t^n=c*(f t^n)*c⁻¹
  rw [h.eq,mul_inv_cancel_right]

theorem locally_finite [Group.FG F] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f:F→*G) (large : ¬Group.IsVirtuallyCyclic f.range) :
    ∀J:Subgroup G,J≤V f→J.FG→Finite J := by
  obtain ⟨v,fv⟩ := MapDirections.infinite_value tf m wp f large
  have live := (MapDirections.infinite_iff _).mpr fv
  obtain ⟨t,move⟩ := MapDirections.moves_direction tf m wp f large (f v) live
  let y := t*v*t⁻¹
  have shift : f y=MullerSchupp.ParentCosets.conj (f t) (f v) := MapDirections.map_conj f t v
  have yinf : InfiniteOrder (f y) := shift ▸ MullerSchupp.ParentCosets.infinite_conj _ live
  have apart : ¬Related (f v) (f y) := by rw [shift]; exact move
  have lines : MullerSchupp.ParentCosets.LocalLines G := TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)
  intro J sub fg
  let _ := (Group.fg_iff_subgroup_fg J).mpr fg
  apply MapDirections.torsion_subgroup tf m wp J
  intro x
  by_contra no
  have inf : InfiniteOrder (x:G) := (MapDirections.infinite_iff _).mpr (fun fin => no
    (isOfFinOrder_iff_pow_eq_one.mpr (by obtain ⟨n,hn,e⟩ := fin.exists_pow_eq_one; exact ⟨n,hn,Subtype.ext e⟩)))
  exact apart (MullerSchupp.ParentCosets.related_trans (lines live (contained f v (sub x.property)) inf)
    (MullerSchupp.ParentCosets.related_symm (lines yinf (contained f y (sub x.property)) inf)))

def FiniteAction (G : Type) [Group G] := ∀L K:Subgroup G, L.FG → ∀norm:L≤Subgroup.normalizer (K:Set G),
  (∀J:Subgroup G,J≤K→J.FG→Finite J) → Finite (WellNestedWordProblem.NormalizerReduction.action L K norm).range

theorem uniform_fix [Group.FG F] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (finite : FiniteAction G) (f:F→*G)
    (large : ¬Group.IsVirtuallyCyclic f.range) :
    ∃H:Subgroup F,H.FiniteIndex ∧ ∀x∈H,∀c∈V f,Commute c (f x) := by
  let act := WellNestedWordProblem.NormalizerReduction.action f.range (V f) (normalizes f)
  let _ : Finite act.range := finite _ _ ((Group.fg_iff_subgroup_fg f.range).mp inferInstance) _ (locally_finite tf m wp f large)
  let π := act.rangeRestrict.comp f.rangeRestrict
  refine ⟨π.ker,?_,?_⟩
  · exact Subgroup.finiteIndex_ker π
  · intro x hx c hc
    have e : act (f.rangeRestrict x)=1 := congrArg Subtype.val (show π x=1 from hx)
    have y := congrArg (fun h : MulAut (V f) => ((h ⟨c,hc⟩ : V f):G)) e
    change (f x)*c*(f x)⁻¹=c at y
    change c*f x=f x*c
    simpa [mul_assoc] using (congrArg (·*f x) y).symm

#print axioms uniform_fix
end WNPlane.VirtualCentralizer
