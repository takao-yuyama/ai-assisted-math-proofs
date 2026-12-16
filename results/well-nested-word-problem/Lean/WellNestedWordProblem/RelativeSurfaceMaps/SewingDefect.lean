import WellNestedWordProblem.RelativeSurfaceMaps.SewingRank
import WellNestedWordProblem.RelativeSurfaceMaps.OpenQuadraticChart
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Sewing Spanning
variable {I E K H J:Type} {X C:I→Type} [Group H] {a:J→H} [Nonempty K]
variable [Fintype I] [Fintype E] [∀i,Fintype (X i)] {D:Datum X E}
variable (W:(i:I)→C i→Word (X i)) (part:(E×Bool)⊕K≃(i:I)×C i)

/-- Exact additivity of the rank defect for an open sewn component.
The lower bound comes from relative quadratic elimination. The upper
bound uses large finite quotients of the full seam presentation. -/
theorem sewing_defect (once:∀i,Function.Bijective (letterAt (W i))) (given:∀s,sides D s=bundled W (part (.inl s)))
    (l:List E) (no:l.Nodup) (all:∀e,e∈l) (ls:List K) (unique:ls.Nodup) (onto:∀j,j∈ls)
    (none:Polygon.Open.Excludes (BasedGroup D l))
    (live:∀e,¬IsOfFinOrder (value ((generated D (SurfaceGraph.Spanning.inTree D.tree) l all).vertex (D.src e)) (D.front e)))
    (f:Hom a (fun k=>value (gen (rows D (SurfaceGraph.Spanning.inTree D.tree) l)) (Sewing.Open.markedWord W part (SurfaceGraph.Spanning.inTree D.tree) k))):
    ∃C':QuadraticChart a K, (Nat.card C'.X:ℤ)-1=∑i,((Nat.card (X i):ℤ)-1) ∧ C'.map.port=f.port ∧ C'.map.degree=f.degree:=by
  classical
  let _ : Fintype (Alph X (SurfaceGraph.Spanning.inTree D.tree)):=Fintype.ofFinite _
  obtain ⟨q,lower,ports,weights,⟨basis⟩⟩:=open_sewing_chart (SurfaceGraph.Spanning.inTree D.tree) W part once given l no all ls unique onto none f
  have upper:=upper_rank D l all basis.symm live
  have tree:=Spanning.euler D.tree
  have enum:l.toFinset=Finset.univ:=by ext e;simp [all]
  have length:l.length=Fintype.card E:=by rw [←List.toFinset_card_of_nodup no,enum,Finset.card_univ]
  change Nat.card (Vert X⊕{e:E // ¬SurfaceGraph.Spanning.inTree D.tree e})≤Nat.card q.X+l.length at lower
  rw [Nat.card_sum,length] at lower
  have eq:Nat.card q.X+Fintype.card I=Nat.card (Vert X)+1:=by omega
  refine ⟨q,?_,ports,weights⟩
  change Nat.card q.X+Fintype.card I=Nat.card ((i:I)×X i)+1 at eq
  rw [Nat.card_sigma] at eq
  have sum:((Nat.card q.X):ℤ)+Fintype.card I=(∑i,(Nat.card (X i):ℤ))+1:=by exact_mod_cast eq
  simp only [Nat.card_eq_fintype_card] at sum
  rw [Finset.sum_sub_distrib];simp;linarith
#print axioms sewing_defect
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
