import WNGraphPairMonochromeAxes
import WNGraphPairVertexCrossings
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {I E B:Type} [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E] [Finite B] [DecidableEq B]

/-- If none of the peripheral lines of an irreducible free vertex is
cut, all sufficiently long elements in its coset have the same colour. -/
theorem vertex_color (w:Multiword I E) (min:Minimal w) (ns:¬HasFreeSplitting w) (t₀:Tag w)
    (f:FreeGroup E→*FreeGroup B) (inj:Injective f) (g:FreeGroup B) (b:B→Bool)
    (flat:∀L:Lines w,¬cutLine w min f g b L):∃v,AtInfinity b g f v:=by
  classical
  let c (x:FreeGroup E):=firstSide b (g*f x)
  obtain ⟨N,bound⟩:=pulls_back b f inj g
  have constant:=no_isolated_crossing w min ns t₀ c N bound (by
    intro x t _
    have eq:EqualEnds b (g*f x) (f (elevationWord w t)):=by
      by_contra bad
      exact flat _ ((cut_at w min f g b x t).mpr bad)
    obtain ⟨m,h⟩:=eq
    exact ⟨m,fun j hj=>by simpa [c,mul_assoc] using h j hj⟩)
  let p:=positive _ _ (immersed_multicycle min) t₀
  refine ⟨c (vertex p N),N+1,fun x far=>?_⟩
  have ne:x≠1:=by intro h;simp [h] at far
  obtain ⟨r,h⟩:=through x ne
  have keep:=(eventual_color c N bound).1 r (FreeGroup.norm x) (by omega)
  rw [h] at keep
  exact keep.trans (constant r p)

#print axioms vertex_color
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
