import WNGraphPairLineRows

namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function
variable {I E U:Type} [Fintype I] (w:Multiword I E) (min:Minimal w) (live:∀i,0<(w i).length)
variable [MulAction (FreeGroup E) U]
abbrev lineBase (i:I):=lineOf (cyclicNext w) (cyclicDir w) 1 (baseTag w live i)

theorem relative_place {G V:Type} [Group G] [MulAction G V] (v:V) (x y:G):
    x•v=y•v ↔ y⁻¹*x∈MulAction.stabilizer G v:=by
  change x•v=y•v ↔ (y⁻¹*x)•v=v
  constructor
  · intro eq;rw [mul_smul,eq,inv_smul_smul]
  · intro eq
    simpa [←mul_smul] using congrArg (fun t:V=>y•t) eq

variable (place:I→U) (stab:∀i,MulAction.stabilizer (FreeGroup E) (place i)=Subgroup.zpowers (eval (w i)))
variable (apart:∀i j (x y:FreeGroup E),x•place i=y•place j → i=j)

include min stab in
theorem same_place (i:I) (x y:FreeGroup E):
    x•place i=y•place i ↔ x•lineBase w live i=y•lineBase w live i:=by
  classical
  rw [relative_place (place i),relative_place (lineBase w live i),stab]
  rw [lineBase,line_stabilizer _ _ (immersed_multicycle min)]
  change _ ↔ _ ∈ Subgroup.zpowers (elevationWord w (baseTag w live i))
  rw [base_reads w live (immersed_multicycle min) i]

noncomputable def incidence (L:BoundaryCut.Lines w):U:=
  (line_representative w live (immersed_multicycle min) L).choose•place (lineRow w L)

omit [Fintype I] in
@[simp] theorem row_action (x:FreeGroup E) (L:BoundaryCut.Lines w):lineRow w (x•L)=lineRow w L:=by
  induction L using Quotient.inductionOn with | _ p=>rfl

include stab in
theorem incidence_base (i:I) (x:FreeGroup E):incidence w min live place (x•lineBase w live i)=x•place i:=by
  let L:=x•lineBase w live i
  let k:=(line_representative w live (immersed_multicycle min) L).choose
  have eq:L=k•lineBase w live (lineRow w L):=(line_representative w live (immersed_multicycle min) L).choose_spec
  have row:lineRow w L=i:=by simp [L,baseTag]
  change k•place (lineRow w L)=x•place i
  rw [row] at eq ⊢
  exact (same_place w min live place stab i k x).mpr eq.symm

include stab apart in
theorem incidence_injective:Injective (incidence w min live place):=by
  intro L M same
  let i:=lineRow w L
  let j:=lineRow w M
  obtain ⟨x,hx⟩:=line_representative w live (immersed_multicycle min) L
  obtain ⟨y,hy⟩:=line_representative w live (immersed_multicycle min) M
  have xL:L=x•lineBase w live i:=hx
  have yM:M=y•lineBase w live j:=hy
  have eq:x•place i=y•place j:=by
    simpa only [xL,yM,incidence_base w min live place stab] using same
  have ij:=apart i j x y eq
  rw [←ij] at eq yM
  exact xL.trans (((same_place w min live place stab i x y).mp eq).trans yM.symm)

#print axioms incidence_injective
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
