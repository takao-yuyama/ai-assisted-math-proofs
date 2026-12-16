import WNGeometryCountableBoundary
import WNGeometryConeExtension

/-! Infinite intersection of a quasiconvex subgroup with an electric
ball forces it to contain a nonzero power from the original axis family,
up to conjugacy. -/
namespace WellNestedWordProblem.Geometry.Transverse
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

private theorem power_in_subgroup (m:Marking ev) (H:Subgroup G) (a g:G) (b:Bool) (R:Nat)
    (near:∀n:Nat,∃y∈H,(wordDistance m).d y (axis g a b n)≤R) :
    ∃k:Int,k≠0 ∧ g*a^k*g⁻¹∈H := by
  classical
  let O:=wordDistance m
  choose y member close using near
  let F:=(MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  let v (n:Nat):= (y n)⁻¹*axis g a b n
  have mem (n:Nat):v n∈F := by
    apply List.mem_toFinset.mpr; apply MullerSchupp.Treewidth.contains_ball
    change (wordDistance m).d 1 (v n)≤R
    simpa [v] using (translated m (y n)⁻¹ (y n) (axis g a b n)).le.trans (close n)
  let z (n:Nat):F:=⟨v n,mem n⟩
  have no:¬Function.Injective z:=fun inj=>Finite.false (α:=Nat) (Finite.of_injective z inj)
  obtain ⟨i,j,eq,ne⟩:=Function.not_injective_iff.mp no
  let e (i:Nat):Int:=if b then -(i:Int) else i
  have same:v i=v j:=congrArg Subtype.val eq
  have product:g*a^(e i-e j)*g⁻¹=y i*(y j)⁻¹ := by
    have xi:y i*v i=g*a^(e i) := by simp [v,axis,e]
    have xj:y j*v j=g*a^(e j) := by simp [v,axis,e]
    calc
      _=(g*a^(e i))*(g*a^(e j))⁻¹ := by rw [zpow_sub]; group
      _=y i*(y j)⁻¹ := by rw [←xi,←xj,same]; group
  refine ⟨e i-e j,?_,product ▸ H.mul_mem (member _) (H.inv_mem (member _))⟩
  cases b <;> simp [e] <;> omega

theorem infinite_ball_hits_axis (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q) (R:Nat)
    (infinite:{x:G | x∈H ∧ (metric m P).d 1 x≤R}.Infinite) :
    ∃(g:G) (j:J) (k:Int),k≠0 ∧ g*(A.gen (A.base j))^k*g⁻¹∈H := by
  classical
  let O:=wordDistance m
  let E:=metric m P
  have escaping (n:Nat):∃x:G,x∈H ∧ E.d 1 x≤R ∧ n≤O.d 1 x := by
    by_contra! fail
    exact infinite ((MullerSchupp.Treewidth.finiteBall m 1 n).finite_toSet.subset (fun x hx=>
      MullerSchupp.Treewidth.contains_ball m 1 x n (fail x hx.1 hx.2).le))
  choose x inside bound far using escaping
  choose a base last len using fun n=>OrdinaryHyperbolicity.geodesic m 1 (x n)
  obtain ⟨r,start,iso,branch⟩:=Walls.radial_limit m a base (fun n=>(len n) ▸ far n)
  let ray:Ray O (1:G):=⟨r,start,iso⟩
  obtain ⟨L,track⟩:=ordinary_tracks_electric m P sound big embedded C hyp
  have thin (i:Nat):∃y∈H,O.d (r i) y≤Q := by
    obtain ⟨n,_,hi,hit⟩:=branch i 0
    rw [←hit]; exact qc (a n) ((base n) ▸ H.one_mem) ((last n) ▸ inside n) i hi
  have bounded (i:Nat):E.d 1 (r i)≤L+R := by
    obtain ⟨n,_,hi,hit⟩:=branch i 0
    obtain ⟨w,b0,bn,wl⟩:=electric_geodesics m P 1 (x n)
    obtain ⟨j,hj,dt⟩:=track (a n) w ((base n).trans b0.symm) ((last n).trans bn.symm) i hi
    have lengthAt:=w.from_first j hj; rw [b0] at lengthAt
    have d:=E.triangle 1 (w.v j) (r i); rw [E.symm (w.v j) (r i),←hit] at d
    change E.d ((a n).v i) (w.v j)≤L at dt
    change E.d 1 (w.v j)=j at lengthAt
    rw [wl] at hj; change j≤E.d 1 (x n) at hj
    rw [←hit]; have br:=bound n; omega
  have per:PeripheralRay m P r := by
    by_contra no
    obtain ⟨n,esc⟩:=escapes_balls m P sound big embedded C hyp r start iso no (L+R) 1
    exact (Nat.not_lt_of_ge (bounded n)) (esc n le_rfl)
  obtain ⟨g,j,S,hS⟩:=per
  obtain ⟨b,M,sh⟩:=peripheral_shadows m P big ray g j S hS
  obtain ⟨k,nz,mem⟩:=power_in_subgroup m H (A.gen (A.base j)) g b (Q+M) (by
    intro n; obtain ⟨i,atI⟩:=sh n; obtain ⟨y,hy,close⟩:=thin i
    refine ⟨y,hy,(O.triangle y (r i) _).trans (Nat.add_le_add ?_ atI)⟩
    rw [O.symm]; exact close)
  exact ⟨g,j,k,nz,mem⟩

#print axioms infinite_ball_hits_axis
end WellNestedWordProblem.Geometry.Transverse
