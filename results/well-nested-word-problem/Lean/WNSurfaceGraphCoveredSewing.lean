import WNSurfaceGraphCoveredPeripherals
import WNSurfaceGraphMatchedBoundaries
import WNSurfaceGraphReorient
import WNSurfaceGraphSewnSurface
namespace WellNestedWordProblem.SurfaceGraph.Rim
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {A Q:Type} [Group A] [Group Q] [Finite Q] {g b:ℕ}

structure Atlas (m:Model A g (b+1)) (π:A→*Q) where
  alphabet : Type
  finite : Finite alphabet
  basis : FreeGroup alphabet≃*π.ker
  rim : Carriers m π→Word alphabet
  complete : Function.Bijective (letterAt rim)
  reads : ∀c,∃r:A,π r=(baseSheet c.snd)⁻¹ ∧ (basis (value FreeGroup.of (rim c))).val =
      r*((m.generators.boundary (index c.fst))⁻¹)^orderOf (π (m.generators.boundary (index c.fst)))*r⁻¹

noncomputable def coverAtlas (m:Model A g (b+1)) (π:A→*Q) (sur:Function.Surjective π) : Atlas m π := Classical.choice (by
  obtain ⟨X,fin,j,W,once,read⟩ := covered_peripherals m π sur
  exact ⟨⟨X,fin,j,W,once,read⟩⟩)

end WellNestedWordProblem.SurfaceGraph.Rim
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
variable {I E:Type} {X C:I→Type}
def source (p:E×Bool ≃ (i:I)×C i) (e:E) := (p (e,true)).fst
def target (p:E×Bool ≃ (i:I)×C i) (e:E) := (p (e,false)).fst
def glued (W:(i:I)→C i→Word (X i)) (p:E×Bool ≃ (i:I)×C i) (t:Choice (source p) (target p)) : Datum X E :=
  ⟨source p,target p,fun e=>W _ (p (e,true)).snd,fun e=>W _ (p (e,false)).snd,t⟩

theorem glued_quad (W:(i:I)→C i→Word (X i)) (once:∀i,Function.Bijective (Schreier.letterAt (W i)))
    (p:E×Bool ≃ (i:I)×C i) (t:Choice (source p) (target p))
    (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls) :
    Quadratic (rows (glued W p t) (inTree t) ls).flatten := by
  apply total_quadratic _ _ _ no
  apply matched _ W once p _ ls no all
  rintro ⟨e,b⟩; cases b <;> rfl

variable {A Q:I→Type} [∀i,Group (A i)] [∀i,Group (Q i)] [∀i,Finite (Q i)] {g b:I→ℕ}
variable (m:∀i,Model (A i) (g i) (b i+1)) (π:∀i,A i→*Q i) (sur:∀i,Function.Surjective (π i))
abbrev Carrier (i:I) := Rim.Carriers (m i) (π i)
noncomputable abbrev BasisNames (i:I) := (Rim.coverAtlas (m i) (π i) (sur i)).alphabet
noncomputable def rims (o:I→Bool) (i:I) (c:Carrier m π i) : Word (BasisNames m π sur i) :=
  oriented (o i) ((Rim.coverAtlas (m i) (π i) (sur i)).rim c)
abbrev Matching := E×Bool ≃ (i:I)×Carrier m π i

/-- For actual regular finite covers of compact orientable surface pieces,
the quadratic condition follows from matching every lifted boundary once.
Each piece can be oriented independently. -/
theorem covered_sewn_surface [Finite I] [Fintype E] (o:I→Bool) (p:Matching (E:=E) m π)
    (t:Choice (source p) (target p)) (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls) (root:E)
    (live:let D:=glued (rims m π sur o) p t
          ∀e,¬IsOfFinOrder (value ((generated D (inTree t) ls all).vertex (D.src e)) (D.front e))) :
    let D:=glued (rims m π sur o) p t
    ∃k,0<k ∧ ∃f:SurfaceMCFG.Cayley.Vertex k→*BasedGroup D ls,Function.Injective f := by
  let _ (i:I) : Finite (BasisNames m π sur i) := (Rim.coverAtlas (m i) (π i) (sur i)).finite
  have once (i:I) : Function.Bijective (Schreier.letterAt (rims m π sur o i)) :=
    oriented_once _ _ (Rim.coverAtlas (m i) (π i) (sur i)).complete
  exact sewn_surface _ ls no all root (glued_quad _ once p t ls no all) live

#print axioms covered_sewn_surface
end WellNestedWordProblem.SurfaceGraph.Sewing
