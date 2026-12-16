import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteChambers

/-! The actual elevated edges are face arrows of the corresponding
cubical cells. Any one-dimensional face can be recognized from its
two corners and its named hyperplane. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotEdgeFaces : DecidableEq (Hyperplane X):=Classical.decEq _

def axisOf {a:L} {p q:Sheets X} (e:(cover X).edge a p q):Hyperplane X:=wall X a e.choose
def line {a:L} {p q:Sheets X} (e:(cover X).edge a p q):Cube X:=single a e.choose p.2

theorem line_start {a:L} {p q:Sheets X} (e:(cover X).edge a p q) : (line e).corner ∅=p:=(endpoints a e.choose p.2).1
theorem line_end {a:L} {p q:Sheets X} (e:(cover X).edge a p q) : (line e).corner {axisOf e}=q:=
  (endpoints a e.choose p.2).2.trans (Prod.ext rfl e.choose_spec.symm)
theorem initial_face {a:L} {p q:Sheets X} (e:(cover X).edge a p q) : Face (vertex p) (line e) :=
  (congrArg (fun v=>Face (vertex v) (line e)) (line_start e)).mp (vertex_face (line e) (Finset.empty_subset _))
theorem final_face {a:L} {p q:Sheets X} (e:(cover X).edge a p q) : Face (vertex q) (line e) :=
  (congrArg (fun v=>Face (vertex v) (line e)) (line_end e)).mp (vertex_face (line e) (s:={axisOf e}) Finset.Subset.rfl)

theorem line_face {a:L} {p q:Sheets X} (e:(cover X).edge a p q) (C:Cube X) (s:Finset (Hyperplane X))
    (sub:s⊆C.axes) (h:Hyperplane X) (ha:h∈C.axes) (off:h∉s) (same:axisOf e=h)
    (left:C.corner s=p) (right:C.corner (insert h s)=q) : Face (line e) C := by
  subst h
  refine ⟨s,sub,Finset.disjoint_singleton_right.mpr off,Finset.singleton_subset_iff.mpr ha,?_⟩
  intro t ht
  change t⊆{axisOf e} at ht
  rcases t.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · simpa using (line_start e).trans left.symm
  · obtain rfl:=Finset.mem_singleton.mp (ht hu)
    have et:t={axisOf e}:=Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr hu)
    rw [et,line_end,show s∪{axisOf e}=insert (axisOf e) s by ext; simp]
    exact right.symm

def box (h k:Hyperplane X) (apart:h≠k) (forward:adj X h k) (back:adj X k h)
    {x y z w:V} (xy:(refined X).edge h x y) (xz:(refined X).edge k x z)
    (yw:(refined X).edge k y w) (zw:(refined X).edge h z w) (sheet:Mask X) : Cube X where
  axes:={h,k}
  sheet:=sheet
  point s:=if h∈s then (if k∈s then w else y) else (if k∈s then z else x)
  support s:=by simp
  edges s _ a ha off:=by
    rcases Finset.mem_insert.mp ha with rfl|ak
    · by_cases has:k∈s
      · simpa [off,has,apart,apart.symm] using zw
      · simpa [off,has,apart,apart.symm] using xy
    · obtain rfl:=Finset.mem_singleton.mp ak
      by_cases has:h∈s
      · simpa [off,has,apart,apart.symm] using yw
      · simpa [off,has,apart,apart.symm] using xz
  comm a ha b hb ne:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (ne rfl).elim
    · exact forward
    · exact back
    · exact (ne rfl).elim

#print axioms line_face
#print axioms box
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

