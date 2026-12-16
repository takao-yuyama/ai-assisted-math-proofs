import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingRoute

/-! The union of every component of the carrier incidence graph
is uniformly quasiconvex, including endpoints which lie in red
carriers alone. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex SimpleGraph
variable {V A B:Type} {D:Distance V} {C Q M:Nat} (d:Arrangement D A B C Q M)

def member:A⊕B→Set V | .inl a=>d.black a | .inr b=>d.red b
def cluster (t:A⊕B):Set V:={x|∃v,(carrierGraph d).Reachable t v ∧ x∈member d v}

theorem in_cluster (t v:A⊕B) (seen:(carrierGraph d).Reachable t v):member d v⊆cluster d t:=fun _ h=>⟨v,seen,h⟩

theorem black_join (geo:Geodesic D) (hyp:Rips.FourPoint D C) (t:A⊕B) (a b:A) (ta:(carrierGraph d).Reachable t (.inl a))
    (tb:(carrierGraph d).Reachable t (.inl b)) (x y:V) (hx:x∈d.black a) (hy:y∈d.black b):
    ArcNear D (cluster d t) x y (Q+21*C):=by
  by_cases eq:a=b
  · subst b;exact arc_near_mono (from_carrier hx hy (d.black_convex a) (in_cluster d t (.inl a) ta)) (by omega)
  obtain ⟨p,simple⟩:=ta.symm.trans tb |>.exists_isPath
  have nz:0<p.length:=by
    by_contra! zero
    have len:p.length=0:=by omega
    have e:Sum.inl a=Sum.inl b:=(p.getVert_zero).symm.trans ((congrArg p.getVert len.symm).trans p.getVert_length)
    exact eq (Sum.inl.inj e)
  obtain ⟨r,_⟩:=odd_right p 0 (by omega)
  obtain ⟨route⟩:=path_route p simple r
  let n:=p.length/2
  have crossing (i:Nat):∃s:Arc D,i<n→ s.first∈d.black (route.black i) ∧ s.last∈d.black (route.black (i+1)) ∧
      ∀j≤s.n,s.v j∈d.red (route.red i):=by
    by_cases hi:i<n
    · obtain ⟨v,hv⟩:=route.one i hi
      obtain ⟨w,hw⟩:=route.two i hi
      obtain ⟨s,e,f,_⟩:=geo v w
      exact ⟨s,fun _=>⟨e.symm ▸ hv.1,f.symm ▸ hw.1,d.red_inside _ s (e.symm ▸ hv.2) (f.symm ▸ hw.2)⟩⟩
    · exact ⟨Arc.point D x,fun cap=>False.elim (hi cap)⟩
  choose s hs using crossing
  let chain:Corridor D C Q M n:={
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
  exact corridor_near chain geo hyp (cluster d t)
    (fun i hi=>in_cluster d _ _ (ta.trans (route.reachable_black i hi)))
    (fun i hi=>in_cluster d _ _ (ta.trans (route.reachable_red i hi))) x y
    (Eq.mp (congrArg (fun z=>x∈d.black z) route.start.symm) hx) (Eq.mp (congrArg (fun z=>y∈d.black z) route.finish.symm) hy)

theorem adjacent_of_reached {X:Type} {G:SimpleGraph X} {u v:X} (h:G.Reachable u v) (ne:u≠v):∃x,G.Adj u x:=by
  obtain ⟨p⟩:=h
  cases p with | nil=>exact False.elim (ne rfl) | cons edge _=>exact ⟨_,edge⟩

theorem anchor (t v:A⊕B) (tv:(carrierGraph d).Reachable t v)
    (seen:∃a:A,(carrierGraph d).Reachable t (.inl a)) (x:V) (hx:x∈member d v):
    ∃a:A,∃u∈d.black a,(carrierGraph d).Reachable t (.inl a) ∧
      ArcNear D (cluster d t) x u Q ∧ ArcNear D (cluster d t) u x Q:=by
  cases v with
  | inl a=>
    have near:=from_carrier hx hx (d.black_convex a) (in_cluster d t (.inl a) tv)
    exact ⟨a,x,hx,tv,near,near⟩
  | inr b=>
    obtain ⟨a,ta⟩:=seen
    obtain ⟨z,edge⟩:=adjacent_of_reached (tv.symm.trans ta) (by simp)
    obtain ⟨u,rfl⟩:=other_left b edge
    have via:=tv.trans edge.reachable
    obtain ⟨w,black,red⟩:=edge
    exact ⟨u,w,black,via,from_carrier hx red (d.red_convex b) (in_cluster d t (.inr b) tv),
      from_carrier red hx (d.red_convex b) (in_cluster d t (.inr b) tv)⟩

theorem cluster_quasiconvex (geo:Geodesic D) (hyp:Rips.FourPoint D C) (t:A⊕B):SetConvex D (cluster d t) (Q+25*C):=by
  intro p hx hy i hi
  obtain ⟨v,tv,src⟩:=hx
  obtain ⟨w,tw,dst⟩:=hy
  by_cases existsBlack:∃a:A,(carrierGraph d).Reachable t (.inl a)
  · obtain ⟨a,u,hu,ta,from_,_⟩:=anchor d t v tv existsBlack p.first src
    obtain ⟨b,z,hz,tb,_,back⟩:=anchor d t w tw existsBlack p.last dst
    have middle_:=black_join d geo hyp t a b ta tb u z hu hz
    have begin:=join_near geo C hyp (cluster d t) p.first u z (Q+21*C) (arc_near_mono from_ (by omega)) middle_
    have all:=join_near geo C hyp (cluster d t) p.first z p.last (Q+21*C+2*C) begin (arc_near_mono back (by omega))
    exact (arc_near_mono all (show Q+21*C+2*C+2*C≤Q+25*C by omega)) p rfl rfl i hi
  · cases v with
    | inl a=>exact False.elim (existsBlack ⟨a,tv⟩)
    | inr b=>
      have eq:w=Sum.inr b:=by
        by_contra no
        obtain ⟨u,edge⟩:=adjacent_of_reached (tv.symm.trans tw) (Ne.symm no)
        obtain ⟨a,rfl⟩:=other_left b edge
        exact existsBlack ⟨a,tv.trans edge.reachable⟩
      subst w
      exact (arc_near_mono (from_carrier src dst (d.red_convex b) (in_cluster d t (.inr b) tv)) (show Q≤Q+25*C by omega)) p rfl rfl i hi

#print axioms cluster_quasiconvex
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

