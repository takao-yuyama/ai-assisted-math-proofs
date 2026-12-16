import WNGeometryDetourHull
import WNGeometryHalfspaces

/-! After its first step, a relative geodesic yields a path admissible
for every peripheral tag based at its original starting point.
Returning to that same coset by an edge with its own tag would shorten
the original geodesic. -/
namespace WellNestedWordProblem.Geometry.ElectricAdmissible
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.Walls
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem geodesic_tail (m:Marking ev) (P:Presentation A) (j:J) (g y:G)
    (s:Segment (graph m P).Adj (metric m P) g y) (i:Nat) (positive:1 ≤ i) (valid:i≤(metric m P).d g y) :
    Detour (withMarking m P) j (g⁻¹*s.pt i) (g⁻¹*y) ((metric m P).d g y-i) := by
  let E := metric m P
  by_cases last:i=E.d g y
  · rw [last,s.finish]; simpa [E] using (Detour.nil (P:=withMarking m P) (j:=j) (g⁻¹*y))
  have lt : i<E.d g y := Nat.lt_of_le_of_ne valid last
  have tail := geodesic_tail m P j g y s (i+1) (by omega) (by change i+1≤E.d g y; omega)
  rw [show (metric m P).d g y-i=((metric m P).d g y-(i+1))+1 by change E.d g y-i=E.d g y-(i+1)+1; omega]
  rcases (s.step i lt).2 with ⟨a,eq⟩|⟨k,h,hh,eq⟩
  · change s.pt (i+1)=s.pt i*ev a at eq
    have next : (g⁻¹*s.pt i)*ev a=g⁻¹*s.pt (i+1) := by rw [eq,mul_assoc]
    rw [←next] at tail
    exact .ordinary (ev a) (List.mem_map_of_mem (m.all a)) tail
  · change s.pt (i+1)=s.pt i*h at eq
    have next : (g⁻¹*s.pt i)*h=g⁻¹*s.pt (i+1) := by rw [eq,mul_assoc]
    rw [←next] at tail
    apply Detour.peripheral k h hh _ tail
    rintro rfl bad
    have endp : Peripheral A k (g⁻¹*s.pt (i+1)) := next ▸ (P.subgroup k).mult bad hh
    have short := tagged_edge_length m P (x:=g) (y:=s.pt (i+1)) (Or.inr ⟨k,_,endp,by change s.pt (i+1)=g*(g⁻¹*s.pt (i+1)); group⟩)
    have long := s.exactDist 0 (i+1) (Nat.zero_le _) (by change i+1≤E.d g y; omega)
    rw [s.start,Nat.sub_zero] at long
    omega
termination_by (metric m P).d g y-i
decreasing_by change (metric m P).d g y-(i+1)<(metric m P).d g y-i; dsimp [E] at *; omega

/-- A ray vertex sufficiently far from the initial peripheral coset
forces a return near the basepoint on the ordinary geodesic spanning
the remainder of the electric path. Properness bounds the first jump. -/
theorem first_peripheral_bounded (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (r:Nat→G) (base:r 0=1) (iso:∀i n,i ≤ n → (wordDistance m).d (r i) (r n)=n-i)
    (g:G) (j:J) (k:Nat) (escape:∀R:Nat,∃t,∀h∈peripheralSubgroup P j,R<(wordDistance m).d (r t) (g*h)) :
    ∃t M:Nat,∀n,t ≤ n → ∀s:Segment (graph m P).Adj (metric m P) g (r n),
      1≤(metric m P).d g (r n) → (metric m P).d g (r n)≤k →
      ∀p,Peripheral A j p → s.pt 1=g*p → (wordDistance m).d g (s.pt 1)≤M := by
  let O := wordDistance m
  let E := metric m P
  let H := peripheralSubgroup P j
  obtain ⟨Q,conv⟩ := (PeripheralQuasiconvex.peripheral_data m P sound big embedded j).1
  let Z := O.d 1 g
  obtain ⟨t,away⟩ := escape (3*Z+3*C+Q)
  obtain ⟨M,bound⟩ := bounded_entry m P sound big embedded C hyp j k (Z+t+2*C)
  refine ⟨t,M,?_⟩
  intro n tn s ok short p hp first
  let a : Arc O := ⟨n,r,fun i l h _=>iso i l h⟩
  obtain ⟨b,b0,bp,_⟩ := OrdinaryHyperbolicity.geodesic m 1 (g*p)
  obtain ⟨c,cn,cp,_⟩ := OrdinaryHyperbolicity.geodesic m (r n) (g*p)
  have near := triangle_near C hyp a b c (base.trans b0.symm) cn.symm (bp.trans cp.symm) t tn
  rcases near with ⟨v,vb,near⟩|⟨v,vc,near⟩
  · have groupConv := translate m (H:Set G) Q conv g
    obtain ⟨_,⟨h,hh,rfl⟩,far⟩ := thick_arc m C hyp _ Q groupConv Z b
      ⟨g,⟨1,H.one_mem,by simp⟩,b0 ▸ le_rfl⟩
      ⟨g*p,⟨p,hp,rfl⟩,by rw [bp,O.refl]; omega⟩ v vb
    have tr := O.triangle (r t) (b.v v) (g*h)
    have outside := away h hh
    change O.d (r t) (b.v v)≤2*C at near; change O.d (b.v v) (g*h)≤3*Z+C+Q at far
    change 3*Z+3*C+Q<O.d (r t) (g*h) at outside
    omega
  · have tail := geodesic_tail m P j g (r n) s 1 le_rfl ok
    rw [first,inv_mul_cancel_left] at tail
    let z := translateArc m g⁻¹ c.rev
    have start : z.first=p := by change g⁻¹*c.last=p; rw [cp,inv_mul_cancel_left]
    have finish : z.last=g⁻¹*r n := by change g⁻¹*c.rev.last=g⁻¹*r n; rw [c.rev_last,cn]
    have far := bound p _ hp _ (by change E.d g (r n)-1≤k; change E.d g (r n)≤k at short; omega)
      tail z start finish (c.n-v) (Nat.sub_le ..) (by
        change O.d 1 (g⁻¹*c.v (c.n-(c.n-v)))≤Z+t+2*C
        rw [Nat.sub_sub_self vc]
        have eq := MullerSchupp.CenterGeometry.dist_translate m.norm g⁻¹ g (c.v v)
        change O.d (g⁻¹*g) (g⁻¹*c.v v)=O.d g (c.v v) at eq
        rw [inv_mul_cancel] at eq; rw [eq]
        have fromOrigin := iso 0 t (Nat.zero_le _)
        rw [base,Nat.sub_zero] at fromOrigin
        have tr := O.triangle 1 (r t) (c.v v)
        have last := O.triangle g 1 (c.v v)
        change O.d (r t) (c.v v)≤2*C at near; change O.d 1 (r t)=t at fromOrigin
        rw [O.symm g 1] at last; dsimp [Z]; omega)
    have eq := MullerSchupp.CenterGeometry.dist_translate m.norm g 1 p
    change O.d (g*1) (g*p)=O.d 1 p at eq
    change O.d g (s.pt 1)≤M
    rw [mul_one] at eq; rw [first,eq]; exact far

#print axioms first_peripheral_bounded
end WellNestedWordProblem.Geometry.ElectricAdmissible
