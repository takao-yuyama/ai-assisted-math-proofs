import WNGeometryTreeInducedAxes
import WNPlaneRootedTreeAction

/-! A finite invariant set in an inversion-free tree gives a fixed
vertex. The sum of the squared distances to the finite set is strictly
convex on every geodesic of length two. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.GroupTree SimpleGraph
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G V:Type} [GroupLaw G] {D:Rooted V}
open scoped BigOperators

theorem strict_square {X:SimpleGraph V} (tree:X.IsTree) (o:V) {x m y:V}
    (l:X.Adj m x) (r:X.Adj m y) (ne:x≠y) :
    2*(X.dist o m)^2<(X.dist o x)^2+(X.dist o y)^2 := by
  rcases tree.dist_eq_dist_add_one_of_adj o l with h|h <;>
    rcases tree.dist_eq_dist_add_one_of_adj o r with k|k
  · exact (ne (WNPlane.TreeAction.down_unique tree o m x y l r h.symm k.symm)).elim
  · nlinarith [h,k]
  · nlinarith [h,k]
  · nlinarith [h,k]

noncomputable def cost (D:Rooted V) (F:Finset V) (v:V):Nat:=
  ∑ o∈F,((graph D).dist o v)^2

theorem strict_cost (F:Finset V) (hf:F.Nonempty) {x m y:V}
    (l:D.Adj m x) (r:D.Adj m y) (ne:x≠y) : 2*cost D F m<cost D F x+cost D F y := by
  classical
  unfold cost; rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_lt_sum_of_nonempty hf (fun o _=>strict_square (is_tree D) o l r ne)

theorem minima_close (F:Finset V) (hf:F.Nonempty) {x y:V}
    (hx:∀v,cost D F x≤cost D F v) (hy:∀v,cost D F y≤cost D F v) : (graph D).dist x y≤1 := by
  let X:=graph D
  obtain ⟨p,path,length⟩:=(is_tree D).connected.exists_path_of_dist x y
  by_contra! long
  have two:2≤p.length:=by omega
  let score (i:Nat):=cost D F (p.getVert i)
  have first:score 0≤score 1:=by simpa [score] using hx (p.getVert 1)
  have inc (i:Nat) (interior:i+2≤p.length) : score i≤score (i+1) → score (i+1)<score (i+2) := by
    intro weak
    have ne:p.getVert i≠p.getVert (i+2):=by
      intro eq; have same:=path.getVert_injOn (by change i≤p.length; omega) (by change i+2≤p.length; omega) eq
      omega
    have h:=strict_cost F hf (p.adj_getVert_succ (by omega : i<p.length)).symm
      (p.adj_getVert_succ (by omega : i+1<p.length)) ne
    change 2*score (i+1)<score i+score (i+2) at h; omega
  have above (j:Nat) (bound:j+2≤p.length):score 0<score (j+2) ∧ score (j+1)<score (j+2) := by
    induction j with
    | zero => have h:=inc 0 bound first; exact ⟨first.trans_lt h,h⟩
    | succ j ih =>
      obtain ⟨prev,weak⟩:=ih (by omega)
      have next:=inc (j+1) bound weak.le; exact ⟨prev.trans next,next⟩
  have less:score 0<score p.length:=by simpa only [Nat.sub_add_cancel two] using (above (p.length-2) (by omega)).1
  have abs:=hy x; simp [score] at less; omega

theorem fixed_cost_minimum (A:Action G V D) (g:G) (ni:NoInversion A) (F:Finset V) (hf:F.Nonempty)
    (stable:∀v:V,A.act g v∈F ↔ v∈F) (x:V) (minimum:∀y,cost D F x≤cost D F y) : A.act g x=x := by
  classical
  have inj:Function.Injective (A.act g):=by
    intro a b e
    have rev (v:V):A.act g⁻¹ (A.act g v)=v:=by simpa only [inv_inv] using inverse_move A g⁻¹ v
    exact (rev a).symm.trans ((congrArg (A.act g⁻¹) e).trans (rev b))
  have img:F.image (A.act g)=F := by
    ext v; constructor
    · rintro h; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h; exact (stable _).mpr hu
    · intro h; exact Finset.mem_image.mpr ⟨A.act g⁻¹ v,(stable _).mp ((inverse_move A g v).symm ▸ h),inverse_move A g v⟩
  have same (v:V):cost D F (A.act g v)=cost D F v := by
    unfold cost
    conv_lhs => rw [←img]
    rw [Finset.sum_image (fun _ _ _ _ e=>inj e)]
    exact Finset.sum_congr rfl (fun o _=>by rw [distance_invariant])
  let a:=A.act g x; let b:=A.act g a
  have minA (y:V):cost D F a≤cost D F y:=by rw [show cost D F a=cost D F x from same x]; exact minimum _
  have minB (y:V):cost D F b≤cost D F y:=by rw [show cost D F b=cost D F a from same a]; exact minA _
  by_cases fixed:a=x
  · exact fixed
  have adjacent {v w:V} (small:(graph D).dist v w≤1) (ne:v≠w):D.Adj v w:=by
    change (graph D).Adj v w
    apply SimpleGraph.dist_eq_one_iff_adj.mp
    have pos:=(is_tree D).connected.pos_dist_of_ne ne
    omega
  have l:=adjacent (minima_close F hf minimum minA) (Ne.symm fixed)
  have r:=A.edge g l
  have eq:b=x:=by
    by_contra diff
    have mid:=strict_cost F hf (Or.symm l) r (Ne.symm diff)
    have ac:=same x; have bc:=same a
    change cost D F a=cost D F x at ac; change cost D F b=cost D F a at bc
    change 2*cost D F a<cost D F x+cost D F b at mid; omega
  exact False.elim (ni g x a l rfl eq)

theorem finite_orbit_fixed (A:Action G V D) (g:G) (ni:NoInversion A) (F:Finset V) (hf:F.Nonempty)
    (stable:∀v:V,A.act g v∈F ↔ v∈F) : ∃x:V,A.act g x=x := by
  classical
  obtain ⟨n,⟨x,hx⟩,hm⟩:=(Nat.findX (p:=fun n=>∃v,cost D F v=n) ⟨_,D.root,rfl⟩)
  have minimum (y:V):cost D F x≤cost D F y := by
    rw [hx]; by_contra! lower; exact hm _ lower ⟨y,rfl⟩
  exact ⟨x,fixed_cost_minimum A g ni F hf stable x minimum⟩

/-- For an inversion-free action a cyclic group is elliptic as soon
as a positive power is elliptic. -/
theorem elliptic_of_period (A:Action G V D) (g:G) (ni:NoInversion A) (n:Nat) (hn:0<n)
    (v:V) (period:A.act (g^n) v=v) : ∃x:V,A.act g x=x := by
  classical
  let p (i:Nat):V:=A.act (g^i) v
  have start:p 0=v := by dsimp [p]; rw [pow_zero]; exact A.unit v
  have step (i:Nat):A.act g (p i)=p (i+1) := by dsimp [p]; rw [pow_succ',act_mul]
  have last:p n=v:=period
  let F:Finset V:=(Finset.range n).image p
  have zero:v∈F:=Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hn,start⟩
  apply finite_orbit_fixed A g ni F ⟨v,zero⟩
  intro w
  have forward (u:V) (h:u∈F):A.act g u∈F:=by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h; rw [step]
    have il:=Finset.mem_range.mp hi
    by_cases within:i+1<n
    · exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr within,rfl⟩
    · rw [show i+1=n by omega,last]; exact zero
  refine ⟨?_,forward w⟩
  intro h
  obtain ⟨i,hi,e⟩:=Finset.mem_image.mp h
  let j:=if i=0 then n-1 else i-1
  have ij:i<n:=Finset.mem_range.mp hi
  have small:j<n:=by dsimp [j]; split <;> omega
  have back:A.act g (p j)=p i:=by
    rw [step]; dsimp [j]; split
    · rename_i eq; rw [eq,show n-1+1=n by omega,last,start]
    · rename_i ne; rw [show i-1+1=i by omega]
  have undo (u:V):A.act g⁻¹ (A.act g u)=u:=by simpa only [inv_inv] using inverse_move A g⁻¹ u
  refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr small,?_⟩
  exact (undo _).symm.trans ((congrArg (A.act g⁻¹) (back.trans e)).trans (undo _))

#print axioms elliptic_of_period
#print axioms finite_orbit_fixed
end WellNestedWordProblem.Geometry.TreeSplitting
