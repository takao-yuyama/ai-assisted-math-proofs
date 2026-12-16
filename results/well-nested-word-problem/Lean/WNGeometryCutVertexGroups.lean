import WNGeometryCutOrientations
import WNGeometryCyclicSubdivision

namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.RayBoundary MullerSchupp.NestedWallTree WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {f:G→Bool}
variable {raw:∀g u:G,Compatible {x:G | f (g*x)=true} {x:G | f (u*x)=true}}
variable (I:Invariant (system f raw)) (t:Vertex (system f raw))

theorem tree_stabilizer : Walls.orientationStabilizer (toOrientation t)=CyclicStabilizers.fixes (action I) t := by
  ext g; constructor
  · intro hg; apply Vertex.ext; intro w
    have back:∀U:Set G,Walls.shifted g⁻¹ U∈chosen t ↔ U∈chosen t := (Walls.orientationStabilizer (toOrientation t)).inv_mem hg
    have self:(half w (t.ori w))∈chosen t := (chosen_half t w _).mpr rfl
    have yes:half w (t.ori w)∈chosen (move I g t) := (orientation_move I g t _ _).mpr ((back _).mpr self)
    exact ((chosen_half _ _ _).mp yes).symm
  · intro fix; change move I g t=t at fix
    intro U
    by_cases h:U∈Walls.orbits (seed f)
    · have h':Walls.shifted g U∈Walls.orbits (seed f) := Walls.shift_orbit _ g h
      obtain ⟨w,b,shape⟩:=(all_half _).mp h'
      have rel:=orientation_move I g t w b
      rw [fix,←shape,Walls.shift_inv_shift] at rel
      exact rel
    · have h':Walls.shifted g U∉Walls.orbits (seed f) := fun bad=>h (by simpa using Walls.shift_orbit _ g⁻¹ bad)
      exact ⟨fun yes=>False.elim (h' ((toOrientation t).contained yes)),fun yes=>False.elim (h ((toOrientation t).contained yes))⟩

theorem finite_differences : ((toOrientation t).chosen \ (Walls.principal (seed f) 1).chosen).Finite := by
  classical
  obtain ⟨ws,support⟩:=t.finite
  apply (ws.toFinset.finite_toSet.image (fun w=>half w true)).subset
  rintro _ ⟨⟨w,rfl⟩,absent⟩
  have yes:t.ori w=true := by
    by_contra! no
    apply absent
    exact ⟨(all_half _).mpr ⟨_,_,rfl⟩,by change w.val 1=t.ori w; simp [neutral,no]⟩
  exact ⟨w,List.mem_toFinset.mpr (support _ yes),yes ▸ rfl⟩

include I in
theorem finite_separators (x y:G) : {U | U∈Walls.orbits (seed f) ∧ Walls.changes x y U}.Finite := by
  classical
  obtain ⟨xs,hx⟩:=I.finiteAt x; obtain ⟨ys,hy⟩:=I.finiteAt y
  let F:Finset (Wall f):=(xs++ys).toFinset
  apply ((F.finite_toSet.image (fun w=>half w false)).union (F.finite_toSet.image (fun w=>half w true))).subset
  rintro _ ⟨orbits,changeSide⟩; obtain ⟨w,b,rfl⟩:=(all_half _).mp orbits
  have diff:w.val x≠w.val y := fun eq=>changeSide (by change (w.val x=b) ↔ w.val y=b; rw [eq])
  have wf:w∈F := by
    apply List.mem_toFinset.mpr
    rcases (show ∀a b:Bool,a≠b → a=true ∨ b=true by decide) _ _ diff with left|right
    · exact List.mem_append_left _ (hx _ left)
    · exact List.mem_append_right _ (hy _ right)
  cases b
  · exact Or.inl ⟨w,wf,rfl⟩
  · exact Or.inr ⟨w,wf,rfl⟩

theorem vertex_quasiconvex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (P:Nat) (qc:IsQuasiconvex m (Subgroup.zpowers h) P)
    (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
    (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite)
    (onto:Function.Surjective f) : ∃Q,IsQuasiconvex m (CyclicStabilizers.fixes (action I) t) Q := by
  obtain ⟨Q,both⟩:=cut_quasiconvex m C hyp P qc f stable small onto
  have all:∀U∈seed f,∃Q,SetConvex (wordDistance m) U Q ∧ SetConvex (wordDistance m) Uᶜ Q := by
    intro U mem; have e:U={x | f x=true} := by simpa [seed] using mem
    refine ⟨Q,e ▸ both true,?_⟩
    have neg:Uᶜ={x | f x=false} := by rw [e]; ext x; simp
    rw [neg]; exact both false
  obtain ⟨L,conv⟩:=Walls.orbit_halfspaces m (seed f) all
  rw [←tree_stabilizer I t]
  exact Walls.quasiconvex_of_finite_changes m C hyp (finite_separators I) L conv _ (finite_differences t)

#print axioms vertex_quasiconvex
end WellNestedWordProblem.Geometry.CyclicWallTree
