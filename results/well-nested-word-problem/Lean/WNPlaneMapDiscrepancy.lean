import WNEqualizer
import WNCommensuratorGrowth

/-! If simultaneous infinite values always have the same cyclic
direction, the discrepancies fix each such direction. Two distinct
directions force local finiteness and a finite-index equalizer. -/
namespace WNPlane.MapDirections
open MullerSchupp.ParentCosets (Related InfiniteOrder conj E)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G]

def Same (f g : F→*G) := ∀v,InfiniteOrder (f v)→InfiniteOrder (g v)→Related (f v) (g v)

theorem infinite_iff (a : G) : InfiniteOrder a ↔ ¬IsOfFinOrder a := by
  constructor
  · intro h fin
    obtain ⟨k,hk,e⟩ := fin.exists_pow_eq_one
    exact h k hk ((natPow_project _ _).trans e)
  · intro h k pos eq; exact h (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,(natPow_project _ _).symm.trans eq⟩)

private theorem conjugation (a b : G) : conj a b=a*b*a⁻¹ := rfl

theorem map_conj (f : F→*G) (x v : F) : f (x*v*x⁻¹)=conj (f x) (f v) := by simp [conjugation]

theorem discrepancy_fix {f g : F→*G} (same : Same f g) {v : F} (fv : InfiniteOrder (f v))
    (gv : InfiniteOrder (g v)) (x : F) : E (f v) (WellNestedWordProblem.Equalizer.delta f g x) := by
  have a := same v fv gv
  have first := MullerSchupp.ParentCosets.infinite_conj (f x) fv
  have last_ := MullerSchupp.ParentCosets.infinite_conj (g x) gv
  have rel := same (x*v*x⁻¹) ((map_conj f x v) ▸ first) ((map_conj g x v) ▸ last_)
  rw [map_conj,map_conj] at rel
  have h := MullerSchupp.ParentCosets.related_conj (f x)⁻¹ rel
  have old : conj (f x)⁻¹ (conj (f x) (f v))=f v := by simp [conjugation,mul_assoc]
  have new_ : conj (f x)⁻¹ (conj (g x) (g v))=conj (WellNestedWordProblem.Equalizer.delta f g x) (g v) := by
    simp [conjugation,WellNestedWordProblem.Equalizer.delta,mul_assoc]
  rw [old,new_] at h
  exact MullerSchupp.ParentCosets.related_trans h (MullerSchupp.ParentCosets.related_conj _ (MullerSchupp.ParentCosets.related_symm a))

theorem torsion_subgroup (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (H : Subgroup G) [Group.FG H] (periodic : IsMulTorsion H) : Finite H := by
  obtain ⟨U,v,⟨mv⟩⟩ := fg_marking H
  exact tf H U v mv (subgroup_word_problem m mv.letters mv.all H.subtype Subtype.val_injective
    H.subtype.map_one H.subtype.map_mul wp (val:=v)) periodic

theorem equalizer_of_witnesses [Group.FG F] (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) {f g : F→*G} (same : Same f g) (v w : F)
    (fv : InfiniteOrder (f v)) (gv : InfiniteOrder (g v)) (fw : InfiniteOrder (f w)) (gw : InfiniteOrder (g w))
    (apart : ¬Related (f v) (f w)) : (f.eqLocus g).FiniteIndex := by
  classical
  have local_ : MullerSchupp.ParentCosets.LocalLines G := TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)
  have below (z:F) (fz : InfiniteOrder (f z)) (gz : InfiniteOrder (g z)) :
      WellNestedWordProblem.Equalizer.discrepancy f g ≤ ShortCoset.commensuratorSubgroup (f z) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact discrepancy_fix same fz gz x
  apply WellNestedWordProblem.Equalizer.finite_index_equalizer m wp
  intro J sub fg
  let _ : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr fg
  apply torsion_subgroup tf m wp J
  intro x
  by_contra h
  have inf : InfiniteOrder (x:G) := (infinite_iff _).mpr (fun fin => h ((isOfFinOrder_iff_pow_eq_one).mpr (by
    obtain ⟨n,hn,e⟩ := fin.exists_pow_eq_one
    exact ⟨n,hn,Subtype.ext e⟩)))
  have left := local_ fv (below v fv gv (sub x.property)) inf
  have right := local_ fw (below w fw gw (sub x.property)) inf
  exact apart (MullerSchupp.ParentCosets.related_trans left (MullerSchupp.ParentCosets.related_symm right))

theorem same_of_index {f g : F→*G} (h : (f.eqLocus g).FiniteIndex) : Same f g := by
  intro v _ _
  obtain ⟨n,pos,_,hn⟩ := (f.eqLocus g).exists_pow_mem_of_index_ne_zero h.index_ne_zero v
  change f (v^n)=g (v^n) at hn
  exact ⟨n,n,pos,pos,Or.inl (by simpa only [natPow_project,←map_pow] using hn)⟩

#print axioms equalizer_of_witnesses
end WNPlane.MapDirections
