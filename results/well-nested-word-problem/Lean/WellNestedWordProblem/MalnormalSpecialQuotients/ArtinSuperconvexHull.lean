import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCoordinateHull
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopmentMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood

/-! A quasiconvex orbit in the full hyperbolic local development
has a convex, superconvex, cocompact thickened hull. Every
coordinate is equivariant under left translations, including for
a base model with several vertex orbits. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section
variable {L V:Type} [Fintype L] {E:L→L→Prop}
theorem coordinate_translation (a:L) (g x y:Artin E):coordDist E a (g*x) (g*y)=coordDist E a x y:=by
  classical
  obtain ⟨w,e,m,_⟩:=geodesic_word E x y
  rw [coordinate_count E a x y w e m,coordinate_count E a (g*x) (g*y) w (by simpa [mul_assoc] using e) m]

theorem translate_dist (g x y:Artin E):dist E (g*x) (g*y)=dist E x y:=by
  change size E ((g*x)⁻¹*(g*y))=size E (x⁻¹*y)
  simp [mul_assoc]

theorem hull_move (S:Set (Artin E)) (g:Artin E) (stable:∀z∈S,g*z∈S) {v:Artin E} (hv:v∈hull E S):
    g*v∈hull E S:=by
  intro a y
  obtain ⟨z,hz,h⟩:=hv a (g⁻¹*y)
  refine ⟨g*z,stable _ hz,?_⟩
  unfold branch at h ⊢
  conv => lhs; lhs; lhs;rw [←mul_inv_cancel_left g y]
  conv => rhs; lhs;rw [←mul_inv_cancel_left g y]
  simpa only [coordinate_translation] using h

theorem interval_close {T:Type} (D:Distance T) (geo:Geodesic D) (C:Nat) (hyp:Rips.FourPoint D C)
    (S:Set T) (Q:Nat) (qc:SetConvex D S Q) {x z v:T} (hx:x∈S) (hz:z∈S) (bt:D.d x v+D.d v z=D.d x z):
    ∃s∈S,D.d v s≤C+Q:=by
  obtain ⟨p,p0,p1,n⟩:=geo x z
  let i:=D.d x v
  have small:i≤p.n:=by dsimp [i];omega
  have left:=p.from_first i small
  have right:=p.to_last i small
  rw [p0] at left; rw [p1,n] at right
  have four:=hyp v (p.v i) x z
  rw [D.symm v x] at four
  have bound:D.d v (p.v i)≤C:=by dsimp [i] at *;omega
  obtain ⟨s,hs,e⟩:=qc p (p0 ▸ hx) (p1 ▸ hz) i small
  exact ⟨s,hs,(D.triangle _ _ _).trans (Nat.add_le_add bound e)⟩

variable (X:Local E V) (o:V)
def orbitSites (H:Subgroup (Artin E)):Set (sites X o):={x|x.val∈H}
def thickSites (H:Subgroup (Artin E)) (R:Nat):Set (Artin E):=
  Subtype.val '' (Superconvex.neighborhood (metric X o) (orbitSites X o H) R)
def carrier (H:Subgroup (Artin E)) (R:Nat):Set (Artin E):=sites X o∩hull E (thickSites X o H R)
def inside (H:Subgroup (Artin E)) (R:Nat):Set (sites X o):={v|v.val∈carrier X o H R}

theorem main_hull (H:Subgroup (Artin E)) (h1:H≤loops X o) (C Q:Nat) (hyp:Rips.FourPoint (metric X o) C)
    (qc:SetConvex (metric X o) (orbitSites X o H) Q):
    let R:=Q+4*C
    ContainsLines (metric X o) (inside X o H R) ∧
    (∀h:H,∀v∈carrier X o H R,h.val*v∈carrier X o H R) ∧
    (∀x∈carrier X o H R,∀z∈carrier X o H R,∀m,interval E x m z→m∈carrier X o H R) ∧
    1∈carrier X o H R ∧ ∃B:Nat,∀v∈inside X o H R,∃h∈H,dist E v.val h≤B:=by
  classical
  let D:=metric X o
  let R:=Q+4*C
  let O:=orbitSites X o H
  let B:=Superconvex.neighborhood D O R
  let T:=thickSites X o H R
  let root:sites X o:=⟨1,⟨o,.nil o⟩⟩
  have expand (v:sites X o) (hv:v∈O):v∈B:=⟨v,hv,(D.refl _).le.trans (Nat.zero_le _)⟩
  have baseO:root∈O:=H.one_mem
  have hT:T.Nonempty:=⟨1,root,expand root baseO,rfl⟩
  have thick:SetConvex D B (Q+4*R+C):=hausdorff (geodesic X o) C hyp O B Q R qc (fun _ h=>h)
    (fun v hv=>⟨v,expand v hv,(D.refl _).le.trans (Nat.zero_le _)⟩)
  have th {x z m:Artin E} (hx:x∈T) (hz:z∈T) (bt:interval E x m z):
      ∃k∈T,dist E m k≤C+(Q+4*R+C):=by
    obtain ⟨x,hx,rfl⟩:=hx;obtain ⟨z,hz,rfl⟩:=hz
    let mid:sites X o:=⟨m,metric_convex X o x.property z.property bt⟩
    obtain ⟨k,hk,near⟩:=interval_close D (geodesic X o) C hyp B _ thick hx hz (v:=mid) bt
    exact ⟨k.val,⟨k,hk,rfl⟩,near⟩
  have pool:=bounded_hull E T hT _ (fun _ hx _ hz _ bt=>th hx hz bt)
  have near {v:sites X o} (hv:v∈inside X o H R):∃b∈O,D.d v b≤Fintype.card L*(C+(Q+4*R+C))+R:=by
    obtain ⟨k,⟨w,hw,rfl⟩,d⟩:=pool v.val hv.2
    obtain ⟨b,hb,close⟩:=hw
    exact ⟨b,hb,(D.triangle _ w _).trans (Nat.add_le_add d close)⟩
  have contains {v:sites X o} (h:v∈B):v∈inside X o H R:=⟨v.property,in_hull E T ⟨v,h,rfl⟩⟩
  have move (h:H) (v:sites X o):h.val*v.val∈sites X o:=by
    obtain ⟨p,reading⟩:=v.property
    exact ⟨p,(show Path X o h.val o from h1 h.property).append reading⟩
  have invT (h:H) (z:Artin E) (hz:z∈T):h.val*z∈T:=by
    obtain ⟨v,⟨y,hy,d⟩,rfl⟩:=hz
    exact ⟨⟨h.val*v.val,move h v⟩,⟨⟨h.val*y.val,move h y⟩,H.mul_mem h.property hy,
      (translate_dist h.val v.val y.val).le.trans d⟩,rfl⟩
  refine ⟨bounded_hull_contains_lines (geodesic X o) C Q hyp O (inside X o H R) qc (fun _ h=>contains h)
    ⟨_,fun _ h=>near h⟩,?_,?_,contains (expand root baseO),Fintype.card L*(C+(Q+4*R+C))+R,?_⟩
  · intro h v hv
    exact ⟨move h ⟨v,hv.1⟩,hull_move T h.val (invT h) hv.2⟩
  · intro x hx z hz v bt
    exact ⟨metric_convex X o hx.1 hz.1 bt,convex E T hx.2 hz.2 v bt⟩
  · intro v hv;obtain ⟨b,hb,bd⟩:=near hv;exact ⟨b.val,hb,bd⟩

#print axioms main_hull
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
