import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Arbitrarily long geodesic windows with centres in a fixed
bounded set in a proper graph have an actual two-sided limit
line, with every prescribed pointwise membership condition. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore Set Filter
variable {V:Type} {D:Distance V}

theorem line_of_windows (o:V) (S:Set V) (B:Nat) (proper:∀r,{v:V|D.d o v≤r}.Finite)
    (windows:∀n:Nat,∃f:ℤ→V,D.d o (f 0)≤B ∧ (∀i:ℤ,i.natAbs≤n→f i∈S) ∧
      ∀i j:ℤ,i.natAbs≤n→j.natAbs≤n→i≤j→D.d (f i) (f j)=(j-i).toNat):
    ∃p:Line D,∀i,p.atIndex i∈S:=by
  classical
  choose f centre inside iso using windows
  let F:=hyperfilter Nat
  have large (n:Nat):∀ᶠk:Nat in F,n≤k:=Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  have bounded (i:ℤ):∀ᶠk:Nat in F,D.d o (f k i)≤B+i.natAbs:=by
    filter_upwards [large i.natAbs] with k hi
    have rad:D.d (f k 0) (f k i)=i.natAbs:=by
      rcases le_total 0 i with pos|neg
      · have e:=iso k 0 i (by simp) hi pos;exact e.trans (by omega)
      · rw [D.symm]
        have e:=iso k i 0 hi (by simp) neg
        have eq:(0-i).toNat=i.natAbs:=by omega
        exact e.trans eq
    exact (D.triangle o _ _).trans ((Nat.add_le_add (centre k) rad.le))
  have steady (i:ℤ):∃v,∀ᶠk:Nat in F,f k i=v:=by
    have event:∀ᶠk:Nat in F,∃v∈{v:V|D.d o v≤B+i.natAbs},f k i=v:=(bounded i).mono (fun k h=>⟨_,h,rfl⟩)
    obtain ⟨v,_,e⟩:=(Ultrafilter.eventually_exists_mem_iff (proper _)).mp event
    exact ⟨v,e⟩
  choose p ep using steady
  refine ⟨⟨p,?_⟩,?_⟩
  · intro i j h
    obtain ⟨k,a,b,c,d⟩:=((ep i).and ((ep j).and ((large i.natAbs).and (large j.natAbs)))).exists
    exact a ▸ b ▸ iso k i j c d h
  · intro i
    obtain ⟨k,a,b⟩:=((ep i).and (large i.natAbs)).exists
    change p i∈S
    exact a ▸ inside k i b

/-- The limit of windows in the black set uniformly close to a superconvex
red set lies entirely in their intersection. -/
theorem line_in_intersection_of_windows (o:V) (A Y:Set V) (B R:Nat) (proper:∀r,{v:V|D.d o v≤r}.Finite)
    (super_:ContainsLines D Y)
    (windows:∀n:Nat,∃f:ℤ→V,D.d o (f 0)≤B ∧ (∀i:ℤ,i.natAbs≤n→f i∈A∩neighborhood D Y R) ∧
      ∀i j:ℤ,i.natAbs≤n→j.natAbs≤n→i≤j→D.d (f i) (f j)=(j-i).toNat):
    ∃ p : Line D, ∀ i, p.atIndex i ∈ A ∩ Y := by
  obtain ⟨p, inside⟩ := line_of_windows o _ B proper windows
  have in_red := super_ p ⟨R, fun i => (inside i).2⟩
  exact ⟨p, fun i => ⟨(inside i).1, in_red i⟩⟩

theorem intersection_of_windows (o:V) (A Y:Set V) (B R:Nat) (proper:∀r,{v:V|D.d o v≤r}.Finite)
    (super_:ContainsLines D Y)
    (windows:∀n:Nat,∃f:ℤ→V,D.d o (f 0)≤B ∧ (∀i:ℤ,i.natAbs≤n→f i∈A∩neighborhood D Y R) ∧
      ∀i j:ℤ,i.natAbs≤n→j.natAbs≤n→i≤j→D.d (f i) (f j)=(j-i).toNat):
    (A∩Y).Nonempty:=by
  obtain ⟨p, inside⟩ := line_in_intersection_of_windows o A Y B R proper super_ windows
  exact ⟨p.atIndex 0, inside 0⟩

#print axioms line_in_intersection_of_windows
#print axioms intersection_of_windows
end WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
