import WellNestedWordProblem.RelativeSurfaceMaps.OpenQuadraticBasis
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticCompletion
import WellNestedWordProblem.RelativeSurfaceMaps.OpenSewingWords
import WellNestedWordProblem.RelativeSurfaceMaps.SignedPeripheralMaps
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticFamilies

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Sewing
variable {A H J K:Type} [Group H] [Fintype A] [Nonempty K]
variable {a:J→H}

theorem open_chart (F:Rows A) (r:K→Word A) (ls:List K) (simple:ls.Nodup) (all:∀j,j∈ls)
    (quadratic:Quadratic (F.flatten++ls.flatMap r)) (none:Polygon.Open.Excludes (MultiGroup F))
    (f:Hom a (fun j=>value (gen F) (r j))):
    ∃C:QuadraticChart a K, Nat.card A≤Nat.card C.X+F.length ∧ C.map.port=f.port ∧ C.map.degree=f.degree ∧ Nonempty (MultiGroup F≃*FreeGroup C.X):=by
  obtain ⟨s⟩:=Polygon.Open.open_basis F r ls (by simpa only [List.flatMap_def] using quadratic) none
  obtain ⟨newWord,once,reads⟩:=Polygon.Open.complete (H:=FreeGroup s.Y) s.rim ls simple all (by simpa only [List.flatMap_def] using s.quadratic)
  let f':=Hom.signedLabels (fun j=>value FreeGroup.of (newWord j)) (fun j=>value (gen F) (r j))
    s.chart.symm.toMonoidHom s.chart.symm.injective (fun _=>true) (fun _=>1) (by
      intro j
      change s.chart.symm (value FreeGroup.of (newWord j))=_
      rw [reads,←s.correct,s.chart.symm_apply_apply];simp [signed])
  refine ⟨⟨s.Y,newWord,once,f.comp f'⟩,s.bound,rfl,?_,⟨s.chart⟩⟩
  funext j
  change f.degree j*1=f.degree j
  exact Nat.mul_one _

variable {I E:Type} {X C:I→Type} {D:Datum X E} (van:E→Prop)
variable (W:(i:I)→C i→Word (X i)) (part:(E×Bool)⊕K≃(i:I)×C i)

/-- Sew all paired rims in one connected component and retain all the
unfilled physical labels, with their original covering degrees. -/
theorem open_sewing_chart [Fintype (Alph X van)] (once:∀i,Function.Bijective (letterAt (W i)))
    (given:∀s,sides D s=bundled W (part (.inl s)))
    (l:List E) (no:l.Nodup) (all:∀e,e∈l) (ls:List K) (unique:ls.Nodup) (onto:∀j,j∈ls)
    (none:Polygon.Open.Excludes (GroupOf D van l))
    (f:Hom a (fun j=>value (gen (rows D van l)) (Sewing.Open.markedWord W part van j))):
    ∃C':QuadraticChart a K,Nat.card (Alph X van)≤Nat.card C'.X+l.length ∧
       C'.map.port=f.port ∧ C'.map.degree=f.degree ∧ Nonempty (GroupOf D van l≃*FreeGroup C'.X):=by
  simpa only [GroupOf,rows,List.length_map] using open_chart (rows D van l) (Sewing.Open.markedWord W part van) ls unique onto
    (Sewing.Open.open_quadratic W part van once given l no all ls unique onto) none f

#print axioms open_sewing_chart
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
