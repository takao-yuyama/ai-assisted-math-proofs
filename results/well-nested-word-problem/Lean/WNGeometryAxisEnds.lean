import WNGeometryBasedRays

/-! A bounded-jump integer sequence that is unbounded in one direction
covers that entire half-line with uniformly bounded gaps. Applied to
the exponents tracking a geodesic ray, this gives at most two directions
per cyclic coset. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def axis (g a:G) (b:Bool) (n:Nat) : G := g*a^(if b then -(n:Int) else (n:Int))

def Shadows (m:Marking ev) (r:Ray (wordDistance m) 1) (s:Nat→G) :=
  ∃W:Nat,∀n,∃i,(wordDistance m).d (r.pt i) (s n)≤W

theorem shadow_unique (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (s:Nat→G) (inj:Function.Injective s) {r u:Ray (wordDistance m) 1}
    (one:Shadows m r s) (two:Shadows m u s) : Same r u := by
  classical
  let O := wordDistance m
  obtain ⟨P,p⟩ := one; obtain ⟨Q,q⟩ := two
  refine ⟨2*C,same_of_arbitrarily_close C hyp r u (P+Q) ?_⟩
  intro k
  have far : ∃n,k+P+Q<O.d 1 (s n) := by
    by_contra! bound
    let B := MullerSchupp.Treewidth.finiteBall m 1 (k+P+Q)
    let into (n:Nat) : {x:G // x∈B} := ⟨s n,MullerSchupp.Treewidth.contains_ball m 1 _ _ (bound n)⟩
    exact (Finite.false (α:=Nat)) (Finite.of_injective into (fun a b eq=>inj (congrArg Subtype.val eq)))
  obtain ⟨n,far⟩ := far
  obtain ⟨i,di⟩ := p n; obtain ⟨j,dj⟩ := q n
  change O.d (r.pt i) (s n)≤P at di; change O.d (u.pt j) (s n)≤Q at dj
  have first := O.triangle 1 (r.pt i) (s n); rw [r.rad] at first
  have second := O.triangle 1 (u.pt j) (s n); rw [u.rad] at second
  have bridge := O.triangle (r.pt i) (s n) (u.pt j); rw [O.symm (s n) (u.pt j)] at bridge
  exact ⟨i,j,by omega,by omega,bridge.trans (Nat.add_le_add di dj)⟩

private theorem cross_index (e:Nat→Int) (L:Nat) (step:∀i,e (i+1)≤e i+L)
    (grow:∀k:Nat,∃i,(k:Int)≤e i) (k:Nat) :
    ∃i,(k:Int)≤e i ∧ e i≤k+L+(e 0).natAbs := by
  classical
  let i := Nat.find (grow k)
  have reached : (k:Int)≤e i := Nat.find_spec (grow k)
  refine ⟨i,reached,?_⟩
  cases val:i with
  | zero => omega
  | succ j =>
    have before : ¬((k:Int)≤e j) := Nat.find_min (grow k) (by change j < i; omega)
    have bound := step j; omega

theorem axis_dist (m:Marking ev) (g a:G) (i j:Int) :
    (wordDistance m).d (g*a^i) (g*a^j)=(wordDistance m).d 1 (a^(j-i)) := by
  let O := wordDistance m
  have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (g*a^i) 1 (a^(j-i))
  change O.d ((g*a^i)*1) (g*a^i*a^(j-i))=O.d 1 (a^(j-i)) at eq
  simpa [mul_assoc,←zpow_add] using eq

theorem near_one_axis (m:Marking ev) (r:Ray (wordDistance m) 1) (g a:G)
    (inj:Function.Injective (fun t:Int=>a^t)) (e:Nat→Int) (W:Nat) (track:∀i,(wordDistance m).d (r.pt i) (g*a^(e i))≤W) :
    ∃b:Bool,Shadows m r (axis g a b) := by
  classical
  let O := wordDistance m
  let B := (MullerSchupp.Treewidth.finiteBall m 1 (2*W+1)).toFinset
  let Z := (B.finite_toSet.preimage inj.injOn).toFinset
  let L := (Z.toList.map Int.natAbs).sum
  have steps (i:Nat) : (e (i+1)-e i).natAbs≤L := by
    have p := O.triangle (g*a^(e i)) (r.pt i) (r.pt (i+1))
    rw [O.symm (g*a^(e i)) (r.pt i),r.iso i (i+1) (by omega)] at p
    have q := O.triangle (g*a^(e i)) (r.pt (i+1)) (g*a^(e (i+1)))
    rw [axis_dist m g a] at q
    change O.d 1 (a^(e (i+1)-e i))≤O.d (g*a^(e i)) (r.pt (i+1))+O.d (r.pt (i+1)) (g*a^(e (i+1))) at q
    have ti := track i; have tj := track (i+1)
    change O.d (r.pt i) (g*a^(e i))≤W at ti; change O.d (r.pt (i+1)) (g*a^(e (i+1)))≤W at tj
    have inZ : e (i+1)-e i∈Z := by
      apply (B.finite_toSet.preimage inj.injOn).mem_toFinset.mpr
      apply List.mem_toFinset.mpr; apply MullerSchupp.Treewidth.contains_ball
      change O.d 1 (a^(e (i+1)-e i))≤2*W+1; omega
    exact List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem (Finset.mem_toList.mpr inZ))
  have divergent : (∀k:Nat,∃i,(k:Int)≤e i) ∨ (∀k:Nat,∃i,(k:Int)≤-e i) := by
    by_contra! trapped
    obtain ⟨⟨A,left⟩,⟨b,right⟩⟩ := trapped
    let F := Finset.Icc (-(b:Int)) (A:Int)
    let M := (F.toList.map (fun z=>O.d 1 (g*a^z))).sum
    let n := M+W+1
    have mem : e n∈F := Finset.mem_Icc.mpr ⟨by have := right n; omega,by have := left n; omega⟩
    have cap : O.d 1 (g*a^(e n))≤M := List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem (Finset.mem_toList.mpr mem))
    have total := O.triangle 1 (g*a^(e n)) (r.pt n)
    rw [r.rad,O.symm (g*a^(e n)) (r.pt n)] at total
    have near := track n; change O.d (r.pt n) (g*a^(e n))≤W at near; have nv : n=M+W+1 := rfl; omega
  let budget := L+(e 0).natAbs
  let errors := Finset.Icc (-(budget:Int)) (budget:Int)
  let B' := (errors.toList.map (fun z=>O.d 1 (a^z))).sum
  have witness (b:Bool) (k:Nat) (i:Nat) (gap:(if b then -(k:Int) else (k:Int))-e i∈errors) :
      O.d (r.pt i) (axis g a b k)≤W+B' := by
    have estimate : O.d 1 (a^((if b then -(k:Int) else (k:Int))-e i))≤B' :=
      List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem (Finset.mem_toList.mpr gap))
    have t := O.triangle (r.pt i) (g*a^(e i)) (axis g a b k)
    unfold axis at t ⊢; rw [axis_dist m] at t
    exact t.trans (Nat.add_le_add (track i) estimate)
  rcases divergent with up|down
  · refine ⟨false,W+B',?_⟩; intro k
    obtain ⟨i,lo,hi⟩ := cross_index e L (fun i=>by have := steps i; omega) up k
    refine ⟨i,witness false k i (Finset.mem_Icc.mpr ?_)⟩; simp only [Bool.false_eq_true,ite_false]
    dsimp only [budget]; simp only [Nat.cast_add]; omega
  · refine ⟨true,W+B',?_⟩; intro k
    obtain ⟨i,lo,hi⟩ := cross_index (fun j=> -e j) L (fun i=>by have := steps i; omega) down k
    refine ⟨i,witness true k i (Finset.mem_Icc.mpr ?_)⟩; simp only [ite_true]
    change -e i≤(k:Int)+L+(-e 0).natAbs at hi
    simp only [Int.natAbs_neg] at hi
    dsimp only [budget]; simp only [Nat.cast_add]; omega

#print axioms near_one_axis
end WellNestedWordProblem.Geometry.RayBoundary
