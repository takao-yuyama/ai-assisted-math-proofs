import WNGraphPairSimpleLift
import WNGraphPairSheetColors
import WNGraphPairOneExceptionalLine
namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay Function
variable {I E B:Type} [Fintype I] [DecidableEq E] [Fintype E] [Nontrivial E]
variable [Finite B] [DecidableEq B]
/-- If the retained turns at every sheet form an uncut Whitehead
graph, a splitting that carries all retained elevations has constant
colour on the basis of the covering subgroup. -/
theorem constant_of_elevated_turns (w : Multiword I E) (H : Subgroup (FreeGroup E))
    [H.FiniteIndex] (minimal : Minimal w) (kept : Sheet H → Tag w → Prop)
    (uncut : ∀ q, Splice.Uncut (fun d e => ∃ t, kept q t ∧ (beforeAt w t, cyclicDir w t) = (d, e)))
    (f : H ≃* FreeGroup B) (b : B → Bool)
    (surv : ∀ x t, kept (atSheet H x) t →
      ∃ (k : FreeGroup B) (v : Bool), k⁻¹ * f (elevated w H x t) * k ∈ sideSubgroup b v) :
    ∀ i j : B, b i = b j := by
  classical
  let paint:=color H f b
  obtain ⟨N,stable⟩:=bounded H f b
  let colour (s:TreeRay E):=paint (vertex s N)
  have bound:=eventual_color paint N stable
  let L (s : TreeRay E) (n : ℕ) (d e : Direction E) :=
    ∃ t, kept (atSheet H (vertex s n)) t ∧ (beforeAt w t, cyclicDir w t) = (d, e)
  have link (s : TreeRay E) (n : ℕ) : Splice.Uncut (L s n) := uncut _
  have imm:=immersed_multicycle minimal
  have constant:=constant_of_turns colour L ⟨N,bound.2⟩
    (connected_forward L (fun s=>connected_of_uncut (link s 0)) (fun s n=>link s (n+1))) (by
      intro s n d e hd he ls
      obtain ⟨t,ok,turn⟩:=ls
      let x:=vertex s n
      let p:=lengthAt w H t (atSheet H x)
      have pos:0<p:=permutation_period_pos _ _
      let z:=elevated w H x t
      have ne:z≠1:=by
        have nz:elevationWord w t≠1:=by
          have read:vertex (positive _ _ imm t) (LoopCover.period (cyclicNext w) t)=elevationWord w t:=pos_shift ..
          have len:=radius (positive _ _ imm t) (LoopCover.period (cyclicNext w) t)
          rw [read] at len
          intro h
          have pos':=permutation_period_pos (cyclicNext w) t
          simp [h] at len;omega
        have grow:=power_length nz p
        intro h
        have killed:x*(elevationWord w t)^p*x⁻¹=1:=congrArg Subtype.val h
        have dead:(elevationWord w t)^p=1:=by simpa [mul_assoc] using congrArg (fun y:FreeGroup E=>x⁻¹*y*x) killed
        simp [dead] at grow;omega
      have carried := surv x t ok
      have ends:=elevation_ends H f b x (elevationWord w t) p z rfl ne carried
      let l:=LoopCover.period (cyclicNext w) t
      have read:vertex (positive _ _ imm t) l=elevationWord w t:=pos_shift _ _ imm t l
      obtain ⟨ld,le⟩:=Prod.mk.inj turn
      subst d; subst e
      exact TreeRay.axis_colors _ _ imm paint N stable s n t l (permutation_period_pos _ _) (iterate_minimalPeriod ..)
        hd he _ read p pos ends)
  intro i j
  obtain ⟨u,hu⟩:=both H f b N stable i
  obtain ⟨v,hv⟩:=both H f b N stable j
  exact hu.symm.trans ((constant u v).trans hv)

/-- In every finite-index subgroup inside the clean normal cover, deleting one
actual elevation of one peripheral leaves no two-sided basis partition
carrying the other peripheral classes. The subgroup need not be normal. -/
theorem clean_deletion (w:Multiword I E) (H:Subgroup (FreeGroup E)) [H.FiniteIndex]
    (minimal:Minimal w) (unsplit:¬HasFreeSplitting w) (na:¬RelativeAmalgam w)
    (nh:¬RelativeHNN w) (np:¬PantsRows w) (sub:H≤(cleanMap w minimal).ker)
    (t₀:Tag w) (q:Sheet H) (f:H≃*FreeGroup B) (b:B→Bool)
    (surv:∀x t,¬deleted w H t₀ q (atSheet H x) t →
      ∃(k:FreeGroup B)(v:Bool),k⁻¹*f (elevated w H x t)*k∈sideSubgroup b v):
    ∀i j:B,b i=b j:=by
  classical
  obtain ⟨skip,unique⟩:=deleted_tag w H minimal sub t₀ q
  exact constant_of_elevated_turns w H minimal (fun q t => t ≠ skip q)
    (fun q => uncut_surviving minimal unsplit na nh np (skip q)) f b
    (fun x t surviving => surv x t (fun hit => surviving (unique _ _ hit)))

/-- Relative indecomposability persists for the full peripheral
family in any finite cover, by the connectedness of the uncut
Whitehead graph. -/
theorem full_cover_colors (w : Multiword I E) (H : Subgroup (FreeGroup E))
    [H.FiniteIndex] (minimal : Minimal w) (unsplit : ¬HasFreeSplitting w)
    (f : H ≃* FreeGroup B) (b : B → Bool)
    (carry : ∀ x t, ∃ (k : FreeGroup B) (v : Bool),
      k⁻¹ * f (elevated w H x t) * k ∈ sideSubgroup b v) :
    ∀ i j : B, b i = b j := by
  have nonsplit : ¬ SplitsBasis w := fun split => unsplit (free_splitting (Represents.refl w) split)
  have conn := connected minimal (support_of_nonsplit nonsplit) nonsplit
  have all := uncut_all (no_cut_vertex minimal conn)
  apply constant_of_elevated_turns w H minimal (fun _ _ => True) _ f b (fun x t _ => carry x t)
  intro q pivot c keeps x y pₓ pᵧ
  apply all pivot c _ x y pₓ pᵧ
  rintro l r pl pr ⟨t, hit⟩
  exact keeps l r pl pr ⟨t, trivial, hit⟩

#print axioms clean_deletion
#print axioms full_cover_colors
end WellNestedWordProblem.GraphPair.Whitehead.Sheets
