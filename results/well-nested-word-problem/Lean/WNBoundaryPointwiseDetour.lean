import WNBoundaryHoroball
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem walk_coordinates {X:Type} {E:X→X→Prop} {P:X→Prop} {x y:X} (h:WalkIn E P x y) :
    ∃(w:Nat→X) (k:Nat),w 0=x ∧ w k=y ∧ (∀i≤k,P (w i)) ∧ ∀i<k,E (w i) (w (i+1)) := by
  induction h with
  | nil hx => exact ⟨fun _=>x,0,rfl,rfl,fun _ _=>hx,fun _ h=>by omega⟩
  | @snoc y z before edge safe ih =>
    obtain ⟨w,k,first,last,out,steps⟩ := ih
    let v (i:Nat) := if i≤k then w i else z
    refine ⟨v,k+1,by simpa [v] using first,by simp [v],?_,?_⟩
    · intro i _
      by_cases h:i≤k
      · simpa [v,h] using out i h
      · simpa [v,h] using safe
    · intro i hi
      by_cases h:i<k
      · simpa [v,h.le,h] using steps i h
      · have eq:i=k := by omega
        subst i; simpa [v,last] using edge

theorem walk_range {X:Type} {E:X→X→Prop} {P:X→Prop} (v:Nat→X) {i j:Nat} (lt:i≤j)
    (safe:∀k,i≤k → k≤j → P (v k)) (step:∀k,i≤k → k<j → E (v k) (v (k+1))) :
    WalkIn E P (v i) (v j) := by
  induction j,lt using Nat.le_induction with
  | base => exact .nil (safe _ le_rfl le_rfl)
  | succ j hj ih =>
    exact .snoc (ih (fun k hk kj=>safe k hk (by omega)) (fun k hk kj=>step k hk (by omega)))
      (step j hj (by omega)) (safe _ (by omega) le_rfl)

private theorem to_metric_edge (m:Marking ev) {x y:G} (h:MullerSchupp.Layers.Edge ev x y) :
    (wordDistance m).d x y≤1 := by
  obtain ⟨a,ha⟩ := h
  have g := m.read_le [a]; change m.norm.len (ev a*1)≤1 at g
  change y=x*ev a at ha
  change m.norm.len (x⁻¹*y)≤1; rw [ha]; simpa using g

/-- A fixed pair on a sphere in a one-ended hyperbolic Cayley graph
can be joined outside a ball with fixed radial loss. The length here
may depend on the points and the radius. -/
theorem pointwise_detour (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (ends:OneEnded ev) (x y:G) (R:Nat)
    (dx:(wordDistance m).d 1 x=R) (dy:(wordDistance m).d 1 y=R) :
    ∃L,BoundedAnnularPath (wordDistance m) 1 x y (4*C) L := by
  classical
  let O := wordDistance m
  let P (u:G) := R≤O.d 1 u+4*C
  let E (u v:G) := O.d u v≤1
  let F := (MullerSchupp.Treewidth.finiteBall m 1 (R-(4*C))).toFinset
  obtain ⟨B,fB,join⟩ := ends F F.finite_toSet
  let N := max R (fB.toFinset.sup (O.d 1)+1)
  have late {u:G} (h:N=O.d 1 u) : u∉B := by
    intro z
    have le := Finset.le_sup (f:=O.d 1) (fB.mem_toFinset.mpr z)
    dsimp [N] at h; omega
  have lift (u:G) (hu:O.d 1 u=R) : ∃a:G,a∉B ∧ WalkIn E P u a := by
    obtain ⟨p,near⟩ := visual m C hyp unb u
    let r := repr p
    change O.d u (r.pt (O.d 1 u))≤4*C at near
    rw [hu] at near
    obtain ⟨arc,start,finish,length⟩ := OrdinaryHyperbolicity.geodesic m u (r.pt R)
    have init : WalkIn E P (arc.v 0) (arc.v arc.n) := by
      apply walk_range arc.v (Nat.zero_le _)
      · intro k _ hk
        have h := arc.from_first k hk; rw [start] at h
        have t := O.triangle 1 (arc.v k) u
        rw [O.symm (arc.v k) u] at t
        change O.d u (arc.v k)=k at h
        change arc.n=O.d u (r.pt R) at length
        dsimp [P]; omega
      · intro k _ hk
        change O.d (arc.v k) (arc.v (k+1))≤1
        rw [arc.iso k (k+1) (by omega) (by omega)]; omega
    change WalkIn E P arc.first arc.last at init
    rw [start,finish] at init
    have endwalk : WalkIn E P (r.pt R) (r.pt N) := by
      apply walk_range r.pt (Nat.le_max_left ..)
      · intro i hi _
        dsimp [P]; change R≤(wordDistance m).d 1 (r.pt i)+4*C; rw [r.rad]; omega
      · intro i _ _
        change (wordDistance m).d (r.pt i) (r.pt (i+1))≤1
        rw [r.iso i (i+1) (by omega)]; omega
    exact ⟨r.pt N,late (r.rad N).symm,init.trans endwalk⟩
  obtain ⟨a,na,sa⟩ := lift x dx
  obtain ⟨b,nb,sb⟩ := lift y dy
  have mid : WalkIn E P a b := by
    apply WalkIn.map id _ (fun _ _ e=>to_metric_edge m e) (join a na b nb)
    intro z hz
    by_contra h
    have small : O.d 1 z≤R-(4*C) := by change ¬(R≤O.d 1 z+4*C) at h; omega
    exact hz (List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 z _ small))
  obtain ⟨w,k,f,l,out,step⟩ := walk_coordinates (sa.trans (mid.trans (sb.reverse (fun u v h=>by
    change O.d v u≤1; rw [O.symm v u]; exact h))))
  exact ⟨k,w,k,f,l,le_rfl,fun i hi=>dx ▸ out i hi,step⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.pointwise_detour
