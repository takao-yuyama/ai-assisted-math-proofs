import WNGeometryRelativeBoundaryColors
import WNGeometryNowhereDenseLimit

/-! A finitely generated one-ended group injected into an ambient
hyperbolic word metric has preconnected two-sided tracked limit set
whenever its image is quasiconvex. This proof uses outside walks and
the ordinary ambient metric directly. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G J T U:Type} [GroupLaw G] [GroupLaw J] {ev:T→G} {gen:U→J}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)

include hyp in
theorem one_ended_limit_set (n:Marking gen) (e:J→*G) (inj:Function.Injective e)
    (ends:OneEnded gen) (Q:Nat) (qc:IsQuasiconvex m e.range Q):
    IsPreconnected (limitSet m e.range):=by
  classical
  let H:=e.range; let S:=limitSet m H; let O:=wordDistance m
  by_cases two:S.Subsingleton
  · exact two.isPreconnected
  obtain ⟨a,aa,b,bb,ab⟩:=Set.not_subsingleton_iff.mp two
  obtain ⟨R,track⟩:=visual_inside_subgroup m C hyp H a b ab aa bb
  have select (j:J):∃p:S,O.d (e j) ((repr p.val).pt (O.d 1 (e j)))≤R:=by
    obtain ⟨p,hp,t⟩:=track (e j) ⟨j,rfl⟩; exact ⟨⟨p,hp⟩,t⟩
  choose v near using select
  let D:=(n.letters.map (fun u=>O.d 1 (e (gen u)))).sum
  have step (x y:J) (edge:MullerSchupp.Layers.Edge gen x y):O.d (e x) (e y)≤D:=by
    obtain ⟨u,hu⟩:=edge; change y=x*gen u at hu
    rw [hu,map_mul]
    have eq:O.d (e x) (e x*e (gen u))=O.d 1 (e (gen u)):=by simpa using translated m (e x) 1 (e (gen u))
    rw [eq]; exact List.single_le_sum (fun u _=>Nat.zero_le u) _ (List.mem_map_of_mem (n.all u))
  let _ : CompactSpace X:=compact_boundary m C hyp
  have compact:IsCompact S:=(closed_limit_set m C hyp H Q qc).isCompact
  apply isPreconnected_iff_preconnectedSpace.mpr
  apply preconnectedSpace_iff_clopen.mpr
  intro A cl
  obtain ⟨k,uniform⟩:=compact_clopen_spacing m C hyp compact A cl
  let radius:=k+2*R+2*D
  let F:=e ⁻¹' ((MullerSchupp.Treewidth.finiteBall m 1 radius).toFinset:Set G)
  have ff:F.Finite:=Finset.finite_toSet _ |>.preimage inj.injOn
  obtain ⟨B,fb,join⟩:=ends F ff
  let Bsize:=fb.toFinset.sup (fun j=>O.d 1 (e j))
  have large {x:J} (ex:x∉F):radius≤O.d 1 (e x):=by
    by_contra! little; exact ex (List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ _ little.le))
  have steady {x y:J} (path:WalkIn (MullerSchupp.Layers.Edge gen) (fun t=>t∉F) x y):(v x∈A ↔ v y∈A):=by
    induction path with
    | nil => exact Iff.rfl
    | @snoc y z previous edge _ ih => exact ih.trans (uniform _ _ (close_near_vertices m _ _ _ _ D R k (step y z edge) (near y) (near z) (large previous.last)))
  have endpoint (z:S):∃j:J,j∉B ∧ (z∈A ↔ v j∈A):=by
    obtain ⟨P,follows⟩:=z.property
    let t:=k+2*R+2*P+Bsize+P+1
    obtain ⟨h,⟨j,rfl⟩,hit⟩:=follows t
    let r:=repr z.val
    have length:O.d 1 (r.pt t)=t:=r.rad t
    change O.d (r.pt t) (e j)≤P at hit
    have rad:=O.triangle 1 (e j) (r.pt t)
    rw [length,O.symm (e j) (r.pt t)] at rad
    have lowerRad:t≤O.d 1 (e j)+P:=rad.trans (Nat.add_le_add_left hit _)
    have out:j∉B:=by
      intro mem
      have lower:O.d 1 (e j)≤Bsize:=Finset.le_sup (f:=fun j=>O.d 1 (e j)) (fb.mem_toFinset.mpr mem)
      dsimp only [t] at lowerRad; omega
    have closest:O.d (r.pt t) ((repr z.val).pt (O.d 1 (r.pt t)))≤R:=by rw [length]; exact (O.refl _).le.trans (Nat.zero_le _)
    exact ⟨j,out,uniform _ _ (close_near_vertices m (r.pt t) (e j) z.val (v j).val P R k hit closest (near j) (by change _≤O.d 1 (r.pt t); rw [length]; dsimp [t]; omega))⟩
  have constant (x y:S):x∈A ↔ y∈A:=by
    obtain ⟨j,jb,jx⟩:=endpoint x; obtain ⟨h,hb,hy⟩:=endpoint y
    exact jx.trans ((steady (join j jb h hb)).trans hy.symm)
  rcases A.eq_empty_or_nonempty with empty|⟨x,xin⟩
  · exact Or.inl empty
  · exact Or.inr (eq_univ_of_forall (fun y=>(constant x y).mp xin))

#print axioms one_ended_limit_set
end WellNestedWordProblem.Geometry.RayBoundary
