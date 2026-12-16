import WNGeometrySchreierPaths

/-! A cyclic subgroup has more than one relative end. The conclusion
uses mathlib's distinct sections of the finite-obstacle component system
for the actual ordinary Schreier graph on right cosets. -/
namespace WellNestedWordProblem.Geometry.Schreier
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible WellNestedWordProblem.Geometry.RayBoundary Set
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

def graph (m:Marking ev) (g:G) : SimpleGraph (Vertex g) where
  Adj u v := u≠v ∧ Adj g ev u v
  symm := by
    constructor; rintro u v ⟨ne,x,y,hx,hy,e⟩
    exact ⟨ne.symm,y,x,hy,hx,e.reverse m⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem ends_from_sides (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n))
    (S:BoundarySides p q) (stable:∀j:Int,∀x,(boundaryAction m C hyp (g^j)) x∈S.left ↔ x∈S.left) :
    Nontrivial (graph m g).end := by
  classical
  let O := wordDistance m; let D := graph m g
  obtain ⟨F,col,finite,edges,tails⟩ := schreier_colors m C hyp inj pos neg S stable
  let B := finite.toFinset
  let Y := ({p,q}:Set _)ᶜ
  let path (s:Y) : ProperPath D := {
    atV := fun n=>vertex g ((repr s.val).pt n)
    step := by
      intro n
      let x := (repr s.val).pt n; let y := (repr s.val).pt (n+1)
      by_cases eq:vertex g x=vertex g y
      · exact Or.inl eq
      · have near : O.d x y=1 := by simpa [x,y] using (repr s.val).iso n (n+1) (Nat.le_succ n)
        obtain ⟨t,adj⟩ := OrdinaryHyperbolicity.edge m x y near
        exact Or.inr ⟨eq,x,y,rfl,rfl,t,adj.symm⟩
    escape := by
      intro K; let M := K.sup (fun v=>O.d 1 (normal m g v))
      obtain ⟨N,past⟩ := tails s.val s.property (M+1)
      refine ⟨N,?_⟩; intro n hn mem
      have low:= (past n hn).1
      have upper:=Finset.le_sup (f:=fun v=>O.d 1 (normal m g v)) mem
      change O.d 1 (normal m g (vertex g ((repr s.val).pt n)))≤M at upper
      change M+1≤O.d 1 (normal m g (vertex g ((repr s.val).pt n))) at low
      omega }
  obtain ⟨l,inL⟩ := S.leftNonempty; obtain ⟨r,inR⟩ := S.rightNonempty
  let u:Y := ⟨l,by change l∈({p,q}:Set _)ᶜ; rw [←S.cover]; exact Or.inl inL⟩
  let v:Y := ⟨r,by change r∈({p,q}:Set _)ᶜ; rw [←S.cover]; exact Or.inr inR⟩
  obtain ⟨N,yes⟩ := tails u.val u.property 0
  obtain ⟨M,no⟩ := tails v.val v.property 0
  refine ⟨(path u).toEnd,(path v).toEnd,ProperPath.ends_differ _ _ B col ?_ ?_ ?_⟩
  · intro x xB y _ adj
    apply edges x _ y adj.2
    exact fun mem=>xB (finite.mem_toFinset.mpr mem)
  · exact ⟨N,fun n large=>(yes n large).2.mp inL⟩
  · exact ⟨M,fun n large h=>Set.disjoint_left.mp S.disjoint ((no n large).2.mpr h) inR⟩

theorem marked_relative_ends (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [Infinite G] (ends:OneEnded ev) [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃h:G,Function.Injective (fun z:Int=>h^z) ∧ Nontrivial (graph m h).end := by
  obtain ⟨_,_,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let _ : ConnectedSpace (Boundary (wordDistance m) (1:G)) := connected_boundary m C hyp ends
  obtain ⟨g,p,q,ne,inj,pos,neg,cut⟩ := marked_cut_pair m P sound big wp law ends
  obtain ⟨n,S,positive,stable⟩ := invariant_sides m C hyp ne inj pos neg cut
  let h := g^n
  have hi : Function.Injective (fun z:Int=>h^z) := by
    intro i j eq
    have exp:g^((n:Int)*i)=g^((n:Int)*j) := by simpa only [zpow_mul,zpow_natCast] using eq
    exact (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt positive : (n:Int)≠0)) (inj exp)
  have upper : Shadows m (repr p) (fun j=>h^j) := by
    obtain ⟨W,witness⟩ := pos; exact ⟨W,fun j=>by simpa [h,←pow_mul] using witness (n*j)⟩
  have lower : Shadows m (repr q) (fun j=>h⁻¹^j) := by
    obtain ⟨W,witness⟩ := neg
    exact ⟨W,fun j=>by simpa [h,inv_pow,←pow_mul] using witness (n*j)⟩
  exact ⟨h,hi,ends_from_sides m C hyp hi upper lower S stable⟩

#print axioms marked_relative_ends
end WellNestedWordProblem.Geometry.Schreier
