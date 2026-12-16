import WNGraphPairGeometricIncidences
import WNGraphPairCrossingForest
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay Function
variable {I E U B:Type} [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E]
variable [DecidableEq B] [Finite B] [MulAction (FreeGroup E) U]
variable (w:Multiword I E) (min:Minimal w) (live:∀i,0<(w i).length)
variable (place:I→U) (stab:∀i,MulAction.stabilizer (FreeGroup E) (place i)=Subgroup.zpowers (eval (w i)))
variable (apart:∀i j (x y:FreeGroup E),x•place i=y•place j→i=j)
variable (f:FreeGroup E→*FreeGroup B) (g:FreeGroup B) (b:B→Bool) (label:U→FreeGroup B)
variable (reads:∀i (x:FreeGroup E),let v:=((g*f x)*f (eval (w i))*(g*f x)⁻¹)
    label (x•place i)=v ∨ (label (x•place i))⁻¹=v)

include stab reads in
theorem incident_cut_iff (L:Lines w):
    cutLine w min f g b L ↔ ¬EqualEnds b 1 (label (TreeRay.incidence w min live place L)):=by
  classical
  obtain ⟨x,hx⟩:=line_representative w live (immersed_multicycle min) L
  let i:=lineRow w L
  have atBase:L=x•lineBase w live i:=hx
  rw [atBase,incidence_base w min live place stab]
  change cutLine w min f g b (lineOf _ _ (x*1) (baseTag w live i)) ↔ _
  rw [mul_one,cut_at,base_reads w live (immersed_multicycle min),←conjugate_ends b (g*f x)]
  rcases reads i x with eq|eq
  · rw [eq]
  · rw [←eq,inverse_ends]

include min live stab apart reads in
/-- At an actual free vertex, a partition of the ambient free basis
cannot cut only one incidence. Equal stabilizers and distinct orbits
identify peripheral axes, including proper powers, with real incidences. -/
theorem vertex_second (ns:¬HasFreeSplitting w) (inj:Injective f) (i:I) (x:FreeGroup E)
    (red:¬EqualEnds b 1 (label (x•place i))):
    ∃v:U,v≠x•place i ∧ ¬EqualEnds b 1 (label v):=by
  let L:=x•lineBase w live i
  have hit:TreeRay.incidence w min live place L=x•place i:=incidence_base w min live place stab i x
  have cut:cutLine w min f g b L:=(incident_cut_iff w min live place stab f g b label reads L).mpr (hit.symm ▸ red)
  obtain ⟨M,diff,other⟩:=distinct_cut w min f g b ns inj L cut
  refine ⟨TreeRay.incidence w min live place M,?_,(incident_cut_iff w min live place stab f g b label reads M).mp other⟩
  intro eq
  exact diff (incidence_injective w min live place stab apart (eq.trans hit.symm))

#print axioms vertex_second
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
