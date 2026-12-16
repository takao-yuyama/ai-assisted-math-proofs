import WNGeometryBoundaryEnds
import WNEndsEssentialTree

namespace WellNestedWordProblem.EndsEssentialTree
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers MullerSchupp.OptimalCutGeometry WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore Filter
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem unit_edge (m:Marking ev) {x y:G} (d:(wordDistance m).d x y = 1) : Edge ev x y := by
  obtain ⟨t,ht⟩ := OrdinaryHyperbolicity.edge m x y d
  exact ⟨t,ht.symm⟩

private theorem ray_of_radius (m:Marking ev) (v:Nat→G)
    (rad:∀i,(wordDistance m).d 1 (v i) = i) (step:∀i,Edge ev (v i) (v (i+1))) :
    ∃r:Ray (Edge ev),r.pt=v := by
  classical
  refine ⟨⟨v,step,?_⟩,rfl⟩
  intro xs
  let size := (wordDistance m).d 1
  refine ⟨xs.toFinset.sup size+1,?_⟩
  intro n large hit
  have le := Finset.le_sup (f:=size) (List.mem_toFinset.mpr hit)
  change (wordDistance m).d 1 (v n) ≤ _ at le
  rw [rad] at le; omega

/-- All coordinates of both limiting paths can be tested against the same
ultrafilter. In particular they arise simultaneously on the original pairs. -/
theorem common_limit (m:Marking ev) (a:Nat→Arc (wordDistance m))
    (start:∀n,(a n).first=1) (long:∀n,n ≤ (a n).n) :
    ∃r:Ray (Edge ev),(∀i,(wordDistance m).d 1 (r.pt i)=i) ∧
      ∀i,∀ᶠ n in (Ultrafilter.of (atTop:Filter Nat)),(a n).v i = r.pt i := by
  classical
  let U := Ultrafilter.of (atTop:Filter Nat)
  have beyond (N:Nat) : ∀ᶠ n in U,N ≤ n := (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  have coord (i:Nat) : ∃g:G,∀ᶠ n in U,(a n).v i=g := by
    let B := (MullerSchupp.Treewidth.finiteBall m 1 i).toFinset
    have mem : ∀ᶠ n in U,∃g∈(B:Set G),(a n).v i=g := by
      filter_upwards [beyond i] with n hn
      refine ⟨_,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ i ?_),rfl⟩
      have h := (a n).from_first i (hn.trans (long n))
      rw [start n] at h; exact h.le
    obtain ⟨g,_,eq⟩ := (Ultrafilter.eventually_exists_mem_iff B.finite_toSet).mp mem
    exact ⟨g,eq⟩
  choose v stable using coord
  have rad (i:Nat) : (wordDistance m).d 1 (v i)=i := by
    obtain ⟨n,hn,hv⟩ := ((beyond i).and (stable i)).exists
    rw [←hv,←start n]
    exact (a n).from_first _ (hn.trans (long n))
  have step (i:Nat) : Edge ev (v i) (v (i+1)) := by
    obtain ⟨n,hn,hi,hj⟩ := ((beyond (i+1)).and ((stable i).and (stable (i+1)))).exists
    apply unit_edge m
    rw [←hi,←hj,(a n).iso i (i+1) (by omega) (hn.trans (long n))]
    omega
  obtain ⟨r,eq⟩ := ray_of_radius m v rad step
  exact ⟨r,eq ▸ rad,eq ▸ stable⟩

theorem interval_walk (m:Marking ev) (a:Arc (wordDistance m)) (start:a.first = 1)
    {F:Set G} {R:Nat} (outside:∀x:G,R ≤ (wordDistance m).d 1 x → x∉F)
    {i j:Nat} (low:R ≤ i) (ij:i ≤ j) (high:j ≤ a.n) :
    WalkIn (Edge ev) (fun g=>g∉F) (a.v i) (a.v j) := by
  induction j,ij using Nat.le_induction with
  | base =>
    exact .nil (outside _ (by rw [←start,a.from_first i high]; exact low))
  | succ j ij ih =>
    refine .snoc (ih (by omega)) (unit_edge m ?_) (outside _ ?_)
    · rw [a.iso j (j+1) (by omega) high]; omega
    · rw [←start,a.from_first (j+1) high]; omega

end WellNestedWordProblem.EndsEssentialTree
#print axioms WellNestedWordProblem.EndsEssentialTree.common_limit
