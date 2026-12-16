import WellNestedWordProblem.MalnormalSpecialQuotients.AnchoredCorridor
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierUnionGeometry

/-! In the carrier tree the black pieces meeting any fixed
neighbourhood of one peripheral elevation have uniformly bounded
diameter. Two consecutive middle red pieces are distinct, and
at least one differs from that elevation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex SimpleGraph
variable {V A B:Type} {D:Distance V} {C Q M:Nat} (d:Arrangement D A B C Q M)
variable (M0:2*(Q+4*C)≤M) (N:Nat)
variable (spread:∀a b,a≠b→∀x∈d.black a,∀y∈d.black b,2*allowance C Q M+max N (3*C)<D.d x y)
variable (overlap:∀a b,a≠b→OverlapBound D (d.red a) (d.red b) (Q+8*C) N)

include M0 spread overlap in
theorem route_bound (geo:Geodesic D) (hyp:Rips.FourPoint D C) (Y:B) (R:Nat)
    {a b:A} (x y:V) (sx:x∈d.black a) (sy:y∈d.black b)
    (left:x∈Superconvex.neighborhood D (d.red Y) R) (right:y∈Superconvex.neighborhood D (d.red Y) R)
    (n:Nat) (route:FamilyRoute (fun a b=>meet (d.black a) (d.red b)) a b n):n≤2*(R+8*C)+4:=by
  classical
  have crossings (i:Nat):∃s:Arc D,i<n→ s.first∈d.black (route.black i) ∧ s.last∈d.black (route.black (i+1)) ∧
      ∀j≤s.n,s.v j∈d.red (route.red i):=by
    by_cases hi:i<n
    · obtain ⟨u,hu⟩:=route.one i hi
      obtain ⟨v,hv⟩:=route.two i hi
      obtain ⟨s,e,f,_⟩:=geo u v
      exact ⟨s,fun _=>⟨e.symm ▸ hu.1,f.symm ▸ hv.1,d.red_inside _ s (e.symm ▸ hu.2) (f.symm ▸ hv.2)⟩⟩
    · exact ⟨Arc.point D x,fun cap=>False.elim (hi cap)⟩
  choose s hs using crossings
  let c:Corridor D C Q M n:={
    black:=fun i=>d.black (route.black i)
    red:=fun i=>d.red (route.red i)
    cross:=s
    black_convex:=fun i _=>d.black_convex _
    red_convex:=fun i _=>d.red_convex _
    inside:=fun i hi=>(hs i hi).2.2
    start:=fun i hi=>(hs i hi).1
    finish:=fun i hi=>(hs i hi).2.1
    separated:=fun i hi=>d.separated _ _ (route.distinct_black i hi)
    overlap:=fun i hi=>d.overlaps _ _ (route.distinct_red i hi) }
  by_contra! far
  let j:=R+8*C+1
  have middle_ (i:Nat) (lo : j ≤ i) (hi : i ≤ j+1):route.red i=Y:=by
    by_contra no
    apply anchored_span c geo hyp M0 (d.red Y) (d.red_convex Y) N R
        (fun i hi=>spread _ _ (route.distinct_black i hi)) x y
        (Eq.mp (congrArg (fun a=>x∈d.black a) route.start.symm) sx)
        (Eq.mp (congrArg (fun a=>y∈d.black a) route.finish.symm) sy)
        left right i (by dsimp [j] at lo;omega) (by dsimp [j] at hi;omega) (by dsimp [j] at hi;omega)
        (overlap _ _ no)
  exact route.distinct_red j (by dsimp [j];omega) ((middle_ j le_rfl (by omega)).trans (middle_ (j+1) (by omega) le_rfl).symm)

include M0 spread overlap in
theorem incidence_distance (geo:Geodesic D) (hyp:Rips.FourPoint D C) (Y:B) (R:Nat)
    {a b:A} (x y:V) (sx:x∈d.black a) (sy:y∈d.black b)
    (left:x∈Superconvex.neighborhood D (d.red Y) R) (right:y∈Superconvex.neighborhood D (d.red Y) R)
    (path:(carrierGraph d).Reachable (.inl a) (.inl b)):
    (carrierGraph d).dist (.inl a) (.inl b)≤2*(2*(R+8*C)+4):=by
  obtain ⟨p,hp⟩:=path.exists_isPath
  obtain ⟨r⟩:=path_route p hp Y
  have len:=route_bound d M0 N spread overlap geo hyp Y R x y sx sy left right _ r
  have even:=entire_even p
  have dist:=(carrierGraph d).dist_le p
  omega

#print axioms incidence_distance
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
