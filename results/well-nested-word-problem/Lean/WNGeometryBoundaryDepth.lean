import WNGeometryBasedRays

/-! Quantitative comparison of ordinary and electric products using
tracking on actual geodesics. A deep electric product is also deep
in the ordinary metric. Near a ray escaping electric balls, agreement
at one ordinary radius makes the electric products large. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.SequenceBoundary
variable {X:Type} {O E:Distance X} {o:X}

def Tracks (O E:Distance X) (L:Nat) := ∀(a:Arc O) (b:Arc E),a.first=b.first → a.last=b.last →
  ∀i≤a.n,∃j≤b.n,E.d (a.v i) (b.v j)≤L

theorem depth_at (D:Distance X) (o:X) (a:Arc D) (k:Nat) (deep:Deep D o k a.first a.last)
    (i:Nat) (hi:i≤a.n) : k≤D.d o (a.v i) := by
  have left := D.triangle o (a.v i) a.first
  have right := D.triangle o (a.v i) a.last
  rw [D.symm (a.v i) a.first,a.from_first i hi] at left
  rw [a.to_last i hi] at right
  unfold Deep at deep; rw [a.endpoints] at deep; omega

theorem ordinary_depth (og:Geodesic O) (eg:Geodesic E) (C L:Nat) (hyp:Rips.FourPoint O C)
    (contract:∀x y,E.d x y≤O.d x y) (track:Tracks O E L) (o x y:X) (k:Nat)
    (deep:Deep E o (k+C+L+1) x y) : Deep O o k x y := by
  obtain ⟨a,ax,ay,al⟩ := og x y
  obtain ⟨b,bx,by',bl⟩ := eg x y
  have deeper : Deep E o (k+C+L+1) b.first b.last := bx ▸ by' ▸ deep
  have atX := depth_at E o b _ deeper 0 (Nat.zero_le _)
  have atY := depth_at E o b _ deeper b.n le_rfl
  change k+C+L+1≤E.d o b.first at atX; rw [bx] at atX
  change k+C+L+1≤E.d o b.last at atY; rw [by'] at atY
  have lx := atX.trans (contract o x); have ly := atY.trans (contract o y)
  by_contra! small
  change ¬(2*k+O.d x y≤O.d o x+O.d o y) at small
  let t := O.d o x-k
  have valid : t≤a.n := by dsimp [t]; omega
  have eq : t+k=O.d o x := by dsimp [t]; omega
  have h := hyp (a.v t) o x y
  have xt := a.from_first t valid; rw [ax] at xt
  have yt := a.to_last t valid; rw [ay] at yt
  rw [O.symm (a.v t) x,xt,yt,O.symm x o,O.symm (a.v t) o] at h
  obtain ⟨j,bj,near⟩ := track a b (ax.trans bx.symm) (ay.trans by'.symm) t valid
  have far := depth_at E o b _ deeper j bj
  have co := contract o (a.v t)
  have tr := E.triangle o (a.v t) (b.v j)
  omega

theorem electric_depth (eg:Geodesic E) (L:Nat) (track:Tracks O E L) (contract:∀x y,E.d x y≤O.d x y)
    (r s:Ray O o) (t i j:Nat) (ti:t ≤ i) (tj:t ≤ j) (d k:Nat)
    (near:O.d (r.pt t) (s.pt t)≤d) (size:k+2*L+d≤E.d o (r.pt t)) : Deep E o k (r.pt i) (s.pt j) := by
  obtain ⟨a,a0,ai,an⟩ := eg o (r.pt i)
  obtain ⟨b,b0,bj,bn⟩ := eg o (s.pt j)
  obtain ⟨u,hu,ru⟩ := track (r.seg i) a (r.start.trans a0.symm) ai.symm t ti
  obtain ⟨v,hv,sv⟩ := track (s.seg j) b (s.start.trans b0.symm) bj.symm t tj
  change E.d (r.pt t) (a.v u)≤L at ru; change E.d (s.pt t) (b.v v)≤L at sv
  have rs := (contract _ _).trans near
  have ou := E.triangle o (a.v u) (r.pt t)
  have ov := E.triangle o (b.v v) (r.pt t)
  have bridge := E.triangle (a.v u) (r.pt t) (b.v v)
  have approx := E.triangle (r.pt t) (s.pt t) (b.v v)
  have first := E.triangle (r.pt i) (a.v u) (b.v v)
  have second := E.triangle (r.pt i) (b.v v) (s.pt j)
  have au := a.from_first u hu; rw [a0] at au
  have bv := b.from_first v hv; rw [b0] at bv
  have ax := a.to_last u hu; rw [ai] at ax
  have bs := b.to_last v hv; rw [bj] at bs
  rw [E.symm (a.v u) (r.pt t)] at ou bridge
  rw [E.symm (b.v v) (r.pt t)] at ov
  rw [E.symm (r.pt i) (a.v u)] at first
  unfold Deep; omega

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem electric_geodesics (m:Marking ev) (P:Presentation A) : Geodesic (metric m P) := by
  intro x y; obtain ⟨s⟩ := (geodesic_graph m P).segments x y
  exact ⟨⟨_,s.pt,s.exactDist⟩,s.start,s.finish,rfl⟩

theorem ordinary_tracks_electric (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) : ∃L,Tracks (wordDistance m) (metric m P) L := by
  obtain ⟨M,h⟩ := ElectricTracking.unit_arcs m P sound big embedded
  exact ElectricTracking.tracks (OrdinaryHyperbolicity.geodesic m) (electric_geodesics m P) C M hyp
    (ElectricTracking.contracting m P) h

#print axioms ordinary_depth
#print axioms electric_depth
end WellNestedWordProblem.Geometry.RayBoundary
