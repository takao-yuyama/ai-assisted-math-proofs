import WNGeometryBottleneck
import MullerSchuppAction
import TreeFreeGroup

/-! With the ordinary word metric the bottleneck separates geodesic lines
by bounded *finite* edge cuts. This supplies the input to the previously
formalized invariant structure tree and finite-index free subgroup. -/
namespace WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Layers MullerSchupp.Treewidth
open MullerSchupp.OptimalCutGeometry MullerSchupp.OptimalCutScore MullerSchupp.OptimalCutSelection
open MullerSchupp.CayleyCutWalls MullerSchupp.NestedWallTree MullerSchupp.Structure
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

noncomputable def wordDistance (m : Marking ev) : Distance G where
  d := dist m.norm
  refl := dist_refl m.norm
  symm := dist_symm m.norm
  triangle := triangle m.norm

theorem WalkIn.reverse {V : Type} {E : V → V → Prop} {A : V → Prop} {x y : V}
    (rev : ∀ u v, E u v → E v u) (p : WalkIn E A x y) : WalkIn E A y x := by
  induction p with
  | nil start => exact .nil start
  | snoc q e h ih => exact (.snoc (.nil h) (rev _ _ e) q.last : WalkIn E A _ _).trans ih

private theorem ray_walk {V : Type} {E : V → V → Prop} {A : V → Prop}
    (p : Nat → V) (a : Nat) (step : ∀ n, E (p n) (p (n+1)))
    (safe : ∀ n, a ≤ n → A (p n)) (n : Nat) (hn : a≤n) : WalkIn E A (p a) (p n) := by
  have grow (d : Nat) : WalkIn E A (p a) (p (a+d)) := by
    induction d with
    | zero => exact .nil (safe _ (by omega))
    | succ d ih => exact .snoc ih (step _) (safe _ (by omega))
  simpa only [Nat.add_sub_of_le hn] using grow (n-a)

private theorem arc_length (vertices : List G) (letters : List T) :
    (vertices.flatMap fun x => letters.map (fun a => (x,x ⋆ ev a))).length =
      vertices.length*letters.length := by
  induction vertices with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

/-- Only separation of opposite tails in actual bi-infinite word geodesics
is required by the finite-cut argument. -/
def LineBottleneck (m : Marking ev) (B : Nat) : Prop :=
  ∀ line : Int → G, (∀ i, Edge ev (line i) (line (i+1))) →
    (∀ i j, dist m.norm (line i) (line j) = (j-i).natAbs) →
    ¬ WalkIn (Edge ev) (fun x => B < dist m.norm (line 0) x)
      (line ((B+1:Nat):Int)) (line (-((B+1:Nat):Int)))

private theorem chosen_splits_of_bottleneck (m : Marking ev) {B : Nat}
    (blocked : LineBottleneck m B) :
    ∃ k, MullerSchupp.WallLineCompactness.SplitsLines m (selected m k) := by
  classical
  let k := (ballWords m.letters (B+1)).length * m.letters.length
  refine ⟨k,?_⟩
  intro line edge geo
  let good (x : G) := B < dist m.norm (line 0) x
  let n := B+1
  let component (x : G) := WalkIn (Edge ev) good (line (n:Int)) x
  let f (x : G) := decide (component x)
  have pos (i : Nat) (hi : n≤i) : good (line (i:Int)) := by
    change B < dist m.norm (line 0) (line (i:Int))
    rw [geo]; simp; dsimp [n] at hi; omega
  have neg (i : Nat) (hi : n≤i) : good (line (-(i:Int))) := by
    change B < dist m.norm (line 0) (line (-(i:Int)))
    rw [geo]; simp; dsimp [n] at hi; omega
  have ends (j : Nat) (large : n≤j) : f (line (j:Int))=true ∧ f (line (-(j:Int)))=false := by
    have yes : component (line (j:Int)) := ray_walk (fun i => line (i:Int)) n
      (fun i => edge (i:Int)) pos j large
    have no : ¬ component (line (-(j:Int))) := by
      intro other
      have opposite := ray_walk (E := Edge ev) (fun i => line (-(i:Int))) n (fun i => by
        have e := Edge.reverse m (edge (-((i+1:Nat):Int)))
        rwa [show -((i+1:Nat):Int)+1 = -(i:Int) by omega] at e) neg j large
      exact blocked line edge geo (other.trans (opposite.reverse (fun _ _ => Edge.reverse m)))
    simp [f,yes,no]
  let xs := finiteBall m (line 0) (B+1)
  let arcs := xs.flatMap fun x => m.letters.map (fun a => (x,x ⋆ ev a))
  have cover (e : G×G) (member : Boundary (Edge ev) f e) : e∈arcs := by
    obtain ⟨x,y⟩ := e
    obtain ⟨step,changed⟩ := member
    have radius : dist m.norm (line 0) x ≤ B+1 := by
      apply Classical.byContradiction
      intro far
      have xy : dist m.norm y x ≤ 1 := by
        obtain ⟨a,ea⟩ := step.reverse m
        change x = y ⋆ ev a at ea
        rw [ea, dist_offset]
        simpa [MullerSchupp.GrammarDifferences.read] using m.read_le [a]
      have tr := triangle m.norm (line 0) y x
      have hx : good x := by dsimp [good]; omega
      have hy : good y := by dsimp [good]; omega
      have same : component x ↔ component y :=
        ⟨fun p => .snoc p step hy,fun p => .snoc p (step.reverse m) hx⟩
      exact changed (by change decide (component x) = decide (component y); rw [propext same])
    have hx : x∈xs := contains_ball m _ _ _ radius
    obtain ⟨a,eq⟩ := step
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨a,m.all a,Prod.ext rfl eq.symm⟩⟩
  have size : arcs.length=k := by
    rw [show arcs.length=xs.length*m.letters.length from arc_length xs m.letters]
    simp [k,xs,finiteBall]
  let r := lineRay m line edge geo true
  let s := lineRay m line edge geo false
  have first : Eventually r f true := ⟨n,fun j hj => (ends j hj).1⟩
  have second : Eventually s f false := ⟨n,fun j hj => (ends j hj).2⟩
  obtain ⟨w,opt⟩ := exists_optimal (k:=k) r s ⟨arcs,cover⟩ ⟨true,first,second⟩ (size ▸ MullerSchupp.CutCard.within cover)
  have choose : ∃ u : G → Bool, u 𝟙=false ∧ Optimal k r s u := by
    cases base : w 𝟙 with
    | false => exact ⟨w,base,opt⟩
    | true => exact ⟨MullerSchupp.OptimalCutScore.neg w,by simp [MullerSchupp.OptimalCutScore.neg,base],optimal_neg opt⟩
  obtain ⟨v,normalized,best⟩ := choose
  obtain ⟨c,⟨i,plus⟩,⟨j,minus⟩⟩ := best.1.2.1
  exact ⟨⟨v,normalized,r,s,best⟩,c,max i j,fun q hq => ⟨plus _ (by omega),minus _ (by omega)⟩⟩

theorem virtually_free_of_line_bottleneck (m : Marking ev) {B : Nat}
    (blocked : LineBottleneck m B) : MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G := by
  obtain ⟨k,splits⟩ := chosen_splits_of_bottleneck m blocked
  let C := selected m k
  let I := invariant C
  let act := action I
  apply MullerSchupp.GroupTree.isVirtuallyFree_of_tree (MullerSchupp.GroupTreeSubdivision.no_inversions act)
  · exact MullerSchupp.GroupTreeSubdivision.finite_orbits act (finite_action_orbits C m)
      (MullerSchupp.Action.finite_edge_orbits I (cofinite C m))
  · exact MullerSchupp.GroupTreeSubdivision.finite_stabilizers act (MullerSchupp.NestedWallTree.finite_stabilizers I
      (MullerSchupp.WallLineCompactness.proper_of_splits m C splits))

/-- When the matching in §7 is already bounded in the ordinary word metric
(e.g. the peripheral list is empty), the conclusion is an actual finite-index
free subgroup of the given group. -/
theorem virtually_free_of_ordinary_endpoint_matching (m : Marking ev) {a b k K : Nat}
    (law : MarkedPolygonLaw (Edge ev) (wordDistance m) a b k K) :
    MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G := by
  have expansion : EdgeExpansion (Edge ev) (Edge ev) (wordDistance m) 0 := by
    intro x y edge
    exact ⟨x,.nil (by change dist m.norm x x ≤ 0; simp),edge⟩
  obtain ⟨B,hit⟩ := bottleneck_of_endpoint_matching law expansion
  apply virtually_free_of_line_bottleneck m (B:=B)
  intro line edge geo
  let n := B+1
  let g := fun i : Nat => line ((i:Int)-(n:Int))
  have step : ∀ i, i<2*n → Edge ev (g i) (g (i+1)) := by
    intro i _
    dsimp [g]
    rw [show (i:Int)+1-(n:Int) = (i:Int)-(n:Int)+1 by omega]
    exact edge _
  have metric : ∀ i j : Nat, i≤j → j≤2*n → (wordDistance m).d (g i) (g j) = j-i := by
    intro i j order _
    change dist m.norm (line _) (line _) = j-i
    rw [geo,show (j:Int)-n-((i:Int)-n) = (j:Int)-i by omega]
    omega
  have no := hit g (2*n) n (by omega) step metric
  have finish : g (2*n) = line (n:Int) := by unfold g; congr 1; omega
  have middle : g n = line 0 := by simp [g]
  have start : g 0 = line (-(n:Int)) := by simp [g]
  rw [finish,middle,start] at no
  exact no

#print axioms virtually_free_of_ordinary_endpoint_matching
end WellNestedWordProblem.Geometry
