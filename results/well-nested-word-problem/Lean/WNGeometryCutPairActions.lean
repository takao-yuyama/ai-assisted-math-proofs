import WNGeometryCyclicWallStabilizers
import MullerSchuppAction
import WNGeometryNoncrossing
import WNGeometrySchreierEnds

/-! A noncrossing cyclic cut pair produces a non-elliptic simplicial
action with virtually infinite cyclic edge stabilizers. A multivalent
pair is always noncrossing. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupTree Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def CyclicTreeAction (G:Type) [GroupLaw G] := ∃(V:Type) (D:Rooted V) (A:Action G V D),
  FiniteOrbits A ∧ MullerSchupp.GroupTreeSubdivision.FiniteEdgeOrbits A ∧ (¬∃v,∀g,A.act g v=v) ∧ ∀u v,D.Adj u v →
    (¬∀g,(A.act g u=u ∧ A.act g v=v) ∨ (A.act g u=v ∧ A.act g v=u)) ∧
    ∃H:Subgroup G,(∀g,g∈H ↔ (A.act g u=u ∧ A.act g v=v) ∨ (A.act g u=v ∧ A.act g v=u)) ∧
      ∃z:H,Function.Injective (fun j:Int=>z^j) ∧ (Subgroup.zpowers z).FiniteIndex

theorem cut_action_data (m:Marking ev) {h:G} (hi:Function.Injective (fun n:Int=>h^n)) (f:G→Bool)
    (inv:∀k:Int,∀x:G,f (h^k*x)=f x)
    (raw:∀a b:G,Compatible {x:G | f (a*x)=true} {x:G | f (b*x)=true})
    (small:∀x:G,{v:Schreier.Vertex h | CyclicWallTree.flip f (Schreier.normal m h v) x=true}.Finite)
    (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ f g=b) :
    let I:=CyclicWallTree.invariant f inv raw m small
    let D:=MullerSchupp.NestedWallTree.tree (CyclicWallTree.system f raw)
    let A:=MullerSchupp.NestedWallTree.action I
    FiniteOrbits A ∧ MullerSchupp.GroupTreeSubdivision.FiniteEdgeOrbits A ∧ (¬∃v,∀g,A.act g v=v) ∧
      ∀u v,D.Adj u v → (¬∀g,(A.act g u=u ∧ A.act g v=v) ∨ (A.act g u=v ∧ A.act g v=u)) ∧
        ∃H:Subgroup G,(∀g,g∈H ↔ (A.act g u=u ∧ A.act g v=v) ∨ (A.act g u=v ∧ A.act g v=u)) ∧
          ∃z:H,Function.Injective (fun j:Int=>z^j) ∧ (Subgroup.zpowers z).FiniteIndex := by
  classical
  let I:=CyclicWallTree.invariant f inv raw m small
  let D:=CyclicWallTree.system f raw
  have allWalls : MullerSchupp.NestedWallTree.WallOrbits I := by
    refine ⟨[CyclicWallTree.atWall f 1],?_⟩; rintro ⟨_,a,rfl⟩
    refine ⟨CyclicWallTree.atWall f 1,by simp,a⁻¹,?_⟩
    change MullerSchupp.NestedWallTree.pull I a⁻¹ (CyclicWallTree.atWall f a)=CyclicWallTree.atWall f 1
    rw [CyclicWallTree.pull_at,mul_inv_cancel]
  refine ⟨CyclicWallTree.cocompact I,MullerSchupp.Action.finite_edge_orbits I allWalls,CyclicWallTree.no_fixed_vertex I m inv small rich,?_⟩
  intro u v edge
  refine ⟨CyclicWallTree.no_fixed_edge I m inv small rich edge,?_⟩
  obtain ⟨⟨_,a,rfl⟩,wall⟩ := (MullerSchupp.NestedWallTree.flip_iff D u v).mpr edge
  let H:=CyclicWallTree.stabilizer I (CyclicWallTree.atWall f a)
  obtain ⟨z,ez,idx⟩:=CyclicWallTree.cyclic_stabilizer I m inv small rich a
  refine ⟨H,CyclicWallTree.edge_stabilizer I wall,z,?_,idx⟩
  intro i j eq
  have val:=congrArg Subtype.val eq
  change z.val^i=z.val^j at val
  have ea : (MulAut.conj a⁻¹) h=z.val := by rw [ez]; simp
  apply hi; apply (MulAut.conj a⁻¹).injective
  rw [map_zpow,map_zpow,ea]; exact val

theorem action_of_cut (m:Marking ev) {h:G} (hi:Function.Injective (fun n:Int=>h^n)) (f:G→Bool)
    (inv:∀k:Int,∀x:G,f (h^k*x)=f x)
    (raw:∀a b:G,Compatible {x:G | f (a*x)=true} {x:G | f (b*x)=true})
    (small:∀x:G,{v:Schreier.Vertex h | CyclicWallTree.flip f (Schreier.normal m h v) x=true}.Finite)
    (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ f g=b) : CyclicTreeAction G :=
  ⟨_,_,_,cut_action_data m hi f inv raw small rich⟩

private theorem action_of_component (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} {p q:Boundary (wordDistance m) (1:G)} (inj:Function.Injective (fun z:Int=>g^z))
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n))
    (n:Nat) (pn:0<n) (S:BoundarySides p q) (stable:∀j:Int,∀x,(boundaryAction m C hyp ((g^n)^j)) x∈S.left ↔ x∈S.left)
    (orb:∀a:G,Compatible S.left ((boundaryAction m C hyp a) '' S.left)) : CyclicTreeAction G := by
  classical
  let h:=g^n
  have hi : Function.Injective (fun z:Int=>h^z) := by
    intro i j eq
    have exp:g^((n:Int)*i)=g^((n:Int)*j) := by simpa only [zpow_mul,zpow_natCast] using eq
    exact (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt pn : (n:Int)≠0)) (inj exp)
  have upper : Shadows m (repr p) (fun j=>h^j) := by
    obtain ⟨W,witness⟩ := pos; exact ⟨W,fun j=>by simpa [h,←pow_mul] using witness (n*j)⟩
  have lower : Shadows m (repr q) (fun j=>h⁻¹^j) := by
    obtain ⟨W,witness⟩ := neg; exact ⟨W,fun j=>by simpa [h,inv_pow,←pow_mul] using witness (n*j)⟩
  obtain ⟨l,hl⟩:=S.leftNonempty; obtain ⟨r,hr⟩:=S.rightNonempty
  have apart:l≠r := fun eq=>Set.disjoint_left.mp S.disjoint (eq ▸ hl) hr
  have lp:l≠p := by intro eq; have hz:=S.cover ▸ (show l∈S.left∪S.right from Or.inl hl); simp [eq] at hz
  have rp:r≠p := by intro eq; have hz:=S.cover ▸ (show r∈S.left∪S.right from Or.inr hr); simp [eq] at hz
  let t:Triple _:=⟨l,r,p,apart,lp,rp⟩
  let f:=vote m C hyp t S.left
  let raw:=CyclicWallTree.vote_raw m C hyp S.left orb t
  let inv:=CyclicWallTree.vote_stable m C hyp S.left stable t
  let small:=CyclicWallTree.vote_small m C hyp hi upper lower S t
  let rich:=votes_both_infinite m C hyp hi upper lower S stable t
  exact action_of_cut m hi f inv raw small rich

theorem cyclic_action_or_crossing (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q:Boundary (wordDistance m) (1:G)} {g:G} (ne:p≠q) (inj:Function.Injective (fun z:Int=>g^z))
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set _)ᶜ)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    CyclicTreeAction G ∨ ∃a:G,Disjoint ((boundaryAction m C hyp a) '' ({p,q}:Set _)) {p,q} ∧
      q∉connectedComponentIn ((boundaryAction m C hyp a) '' ({p,q}:Set _))ᶜ p := by
  classical
  by_cases path:∀a:G,Disjoint ((boundaryAction m C hyp a) '' ({p,q}:Set _)) {p,q} →
      q∈connectedComponentIn ((boundaryAction m C hyp a) '' ({p,q}:Set _))ᶜ p
  · left; obtain ⟨n,S,⟨x,hx,shape⟩,cl,pn,stable⟩:=invariant_component_sides m C hyp ne inj pos neg cut
    apply action_of_component m C hyp inj pos neg n pn S stable
    intro a; rw [shape]; exact component_orbit_of_noncrossing m C hyp inj pos neg (fun y hy=>(cl y hy).1) path hx a
  · right; push Not at path; exact path

theorem multiband_action (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q:Boundary (wordDistance m) (1:G)} {g:G} (ne:p≠q) (inj:Function.Injective (fun z:Int=>g^z))
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n))
    (three:ThreeComponents p q)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    CyclicTreeAction G := by
  have cut:¬IsPreconnected ({p,q}:Set _)ᶜ := by
    intro pc; obtain ⟨x,y,_,hx,hy,_,different,_,_⟩:=three
    exact different (connectedComponentIn_eq (pc.subset_connectedComponentIn hx subset_rfl hy))
  obtain ⟨n,S,⟨x,hx,shape⟩,cl,pn,stable⟩:=invariant_component_sides m C hyp ne inj pos neg cut
  apply action_of_component m C hyp inj pos neg n pn S stable
  intro a; rw [shape]; exact component_orbit_compatible _ p q hx (pole_pair_orbits m C hyp inj pos neg a) cl three

#print axioms cyclic_action_or_crossing
#print axioms multiband_action
end WellNestedWordProblem.Geometry.RayBoundary
