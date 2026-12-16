import WellNestedWordProblem.RelativeSurfaceMaps.GroupDiagram
import WellNestedWordProblem.RelativeSurfaceMaps.CyclicEuler

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Sewing
attribute [local instance] WNPlane.projectInstance
variable {G V B:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)
variable {X:Orbit a→Type} [∀v,DecidableEq (X v)]
variable [Fintype B] [Fintype (Orbit a)] [Fintype (EdgeClass a)] [∀v,Fintype (X v)]

/-- An inversion-free cocompact action of a finite-rank free group on
a tree with finite-rank free vertex stabilizers and infinite cyclic
edge stabilizers has the expected ordinary Euler characteristic. -/
theorem tree_euler (ambient:FreeGroup B≃*G) (no:NoInversion a)
    (b:∀v,FreeFactors.Fix a (d.point v)≃*FreeGroup (X v))
    (z:∀q,Rim (a:=a) (representative d q))
    (span:∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v)
    (live:∀q,¬IsOfFinOrder ((z q):G)):
    Nat.card B+Nat.card (Orbit a)=Nat.card ((v:Orbit a)×X v)+1:=by
  classical
  obtain ⟨T,_,tree⟩:=internal_spanning d
  let D:=orbitDatum d b z T
  let M:=ambientRepresents d b z T tree no span
  apply graph_rank D M ambient
  intro q fin
  have read:value (M.gen.vertex (D.src q)) (D.front q)=(leftRim d _ (z q):G):=by
    change value (fun j=>embedBasis d b _ (FreeGroup.of j)) (b _ (leftRim d _ (z q))).toWord=_
    rw [read_basis]
    simp [embedBasis]
  rw [read] at fin
  obtain ⟨n,pos,kill⟩:=fin.exists_pow_eq_one
  apply live q (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,?_⟩)
  let k:=coord d (representative d q).src
  change (k⁻¹*(z q:G)*k)^n=1 at kill
  have cm:(k⁻¹*(z q:G)*k)^n=k⁻¹*(z q:G)^n*k:=by simpa only [inv_inv] using (conj_pow (a:=k⁻¹) (b:=(z q:G)) (i:=n))
  rw [cm] at kill
  have ret:=congrArg (fun x:G=>k*x*k⁻¹) kill
  simpa [mul_assoc] using ret

#print axioms tree_euler
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
