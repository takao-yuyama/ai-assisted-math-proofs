import WNGeometryOppositePole

/-! Positive powers act with uniform north--south dynamics, on the
concrete boundary, for every compact set outside the opposite pole. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product WellNestedWordProblem.Geometry.SequenceBoundary Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem finite_depth (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p q:RayBoundary.Boundary (wordDistance m) (1:G)) (k:Nat) (away:¬RayBoundary.Close p q k) (i j:Nat) :
    gp m ((RayBoundary.repr p).pt i) ((RayBoundary.repr q).pt j)≤2*((k:Int)+2*C) := by
  let O := wordDistance m; let t := k+2*C; let r := RayBoundary.repr p; let s := RayBoundary.repr q
  have lower : i≤j+O.d (r.pt i) (s.pt j) := by
    have h:=O.triangle 1 (s.pt j) (r.pt i); rw [s.rad,r.rad,O.symm (s.pt j) (r.pt i)] at h; exact h
  have upper : j ≤ i+O.d (r.pt i) (s.pt j) := by
    have h:=O.triangle 1 (r.pt i) (s.pt j); rw [s.rad,r.rad] at h; exact h
  by_contra! high
  change 2*((k:Int)+2*C)<(O.d 1 (r.pt i):Int)+O.d 1 (s.pt j)-O.d (r.pt i) (s.pt j) at high
  rw [s.rad,r.rad] at high
  have early : 2*t+O.d (r.pt i) (s.pt j) ≤ i+j := by dsimp [t]; omega
  have reach : t ≤ i ∧ t ≤ j := by omega
  have join := fellow hyp (r.seg i) (s.seg j) (r.start.trans s.start.symm) t reach.1 reach.2 early
  exact away (checkpoint r s t (2*C) k join le_rfl)

theorem perturb (m:Marking ev) (x y z:G) (B:Nat) (dist:(wordDistance m).d x y≤B) :
    gp m x z≤gp m y z+2*B := by
  let O := wordDistance m
  have left:=O.triangle 1 y x; rw [O.symm y x] at left
  have right:=O.triangle y x z; rw [O.symm y x] at right
  change O.d x y≤B at dist
  change (O.d 1 x:Int)+O.d 1 z-O.d x z≤(O.d 1 y:Int)+O.d 1 z-O.d y z+2*B
  omega

theorem direction_after_translation (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p q x:RayBoundary.Boundary (wordDistance m) (1:G)) (h:G) (a k Bpos Bneg:Nat)
    (pos:(wordDistance m).d ((RayBoundary.repr p).pt ((wordDistance m).d 1 h)) h≤Bpos)
    (neg:(wordDistance m).d h⁻¹ ((RayBoundary.repr q).pt ((wordDistance m).d 1 h))≤Bneg)
    (long:a+(2*(k+2*C)+2*Bneg)+Bpos+2*C≤(wordDistance m).d 1 h)
    (away:¬RayBoundary.Close q x k) : RayBoundary.Close p (move m C hyp h x) a := by
  let O := wordDistance m; let t := O.d 1 h; let y := move m C hyp h x
  let r := RayBoundary.repr p; let s := RayBoundary.repr q
  let u := RayBoundary.repr x; let v := RayBoundary.repr y
  let F := 2*(k+2*C)+2*Bneg
  have tlarge : a+F+Bpos+2*C≤t := long
  have blocked (i:Nat) : gp m h⁻¹ (u.pt i)≤F := by
    have d:=finite_depth m C hyp q x k away t i
    have close:=perturb m h⁻¹ (s.pt t) (u.pt i) Bneg neg
    change gp m (s.pt t) (u.pt i)≤2*((k:Int)+2*C) at d
    dsimp [F]; omega
  let err := 3*t+3*C
  let N' := 4*t+err+F+Bpos+2*C
  refine ⟨N',?_⟩; intro i j il jl
  have iLarge : t ≤ i := by dsimp [N'] at il; omega
  have gt : (2*(t:Int)-F)≤gp m h (h*u.pt j) := by
    have e:=gap_mul m h (u.pt j); have b:=blocked j
    change gp m h (h*u.pt j)=2*(t:Int)-gp m h⁻¹ (u.pt j) at e; omega
  have moved : O.d (v.pt j) (h*u.pt j)≤err := moved_track m C hyp h x j
  have vr : O.d 1 (v.pt j)=j := v.rad j
  have total:=O.triangle 1 (h*u.pt j) (v.pt j)
  rw [vr,O.symm (h*u.pt j) (v.pt j)] at total
  have interior : 2*(t:Int)≤gp m (h*u.pt j) (v.pt j) := by
    change 2*(t:Int)≤(O.d 1 (h*u.pt j):Int)+O.d 1 (v.pt j)-O.d (h*u.pt j) (v.pt j)
    rw [vr,O.symm (h*u.pt j) (v.pt j)]
    dsimp [N'] at jl; omega
  have deep := four m C hyp h (h*u.pt j) (v.pt j)
  have via : 2*(t:Int)-F-C≤gp m h (v.pt j) := by omega
  have along : gp m (r.pt i) (r.pt t)=2*(t:Int) := by
    change (O.d 1 (r.pt i):Int)+O.d 1 (r.pt t)-O.d (r.pt i) (r.pt t)=_
    rw [r.rad,r.rad,O.symm,r.iso t i iLarge]; omega
  have probe:=perturb m (r.pt t) h (r.pt i) Bpos pos
  rw [sym m (r.pt t) (r.pt i),sym m h (r.pt i),along] at probe
  have join := four m C hyp (r.pt i) h (v.pt j)
  have target : 2*(a:Int)≤gp m (r.pt i) (v.pt j) := by omega
  change 2*a+O.d (r.pt i) (v.pt j)≤O.d 1 (r.pt i)+O.d 1 (v.pt j)
  change 2*(a:Int)≤(O.d 1 (r.pt i):Int)+O.d 1 (v.pt j)-O.d (r.pt i) (v.pt j) at target
  omega

theorem north_south_depth (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p q:RayBoundary.Boundary (wordDistance m) (1:G)) {g:G} (inj:Function.Injective (fun z:Int=>g^z))
    (positive:Shadows m (RayBoundary.repr p) (fun n=>g^n)) (negative:Shadows m (RayBoundary.repr q) (fun n=>g⁻¹^n))
    (a k:Nat) : ∃N:Nat,∀n,N≤n → ∀x,¬RayBoundary.Close q x k → RayBoundary.Close p (move m C hyp (g^n) x) a := by
  let O := wordDistance m
  let r := RayBoundary.repr p; let s := RayBoundary.repr q
  obtain ⟨Bpos,hp⟩ := shadow_at_radius m r _ positive
  obtain ⟨Bneg,hq⟩ := shadow_at_radius m s _ negative
  let F := 2*(k+2*C)+2*Bneg
  obtain ⟨N,far⟩ := powers_diverge m inj (a+F+Bpos+2*C)
  refine ⟨N,?_⟩
  intro n long x away
  let h := g^n
  let t := O.d 1 h
  have tlarge : a+F+Bpos+2*C≤t := far n long
  have pos : O.d (r.pt t) h≤Bpos := hp n
  have neg : O.d h⁻¹ (s.pt t)≤Bneg := by
    have hn := hq n
    change O.d (s.pt (powerLength m (g⁻¹) n)) ((g⁻¹)^n)≤Bneg at hn
    rw [power_reverse,inv_pow] at hn
    rw [O.symm]; exact hn
  exact direction_after_translation m C hyp p q x h a k Bpos Bneg pos neg tlarge away

theorem north_south (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p q:RayBoundary.Boundary (wordDistance m) (1:G)) {g:G} (inj:Function.Injective (fun z:Int=>g^z))
    (positive:Shadows m (RayBoundary.repr p) (fun n=>g^n)) (negative:Shadows m (RayBoundary.repr q) (fun n=>g⁻¹^n))
    (U V:Set (RayBoundary.Boundary (wordDistance m) (1:G))) (ou:IsOpen U) (up:p∈U) (ov:IsOpen V) (vq:q∈V) :
    ∃N:Nat,∀n,N≤n → ∀x,x∉V → (boundaryAction m C hyp (g^n)) x∈U := by
  obtain ⟨a,atP⟩ := ou p up
  obtain ⟨k,atQ⟩ := ov q vq
  obtain ⟨N,act⟩ := north_south_depth m C hyp p q inj positive negative a k
  exact ⟨N,fun n hn x hx=>atP _ (act n hn x (fun e=>hx (atQ x e)))⟩

#print axioms north_south
end WellNestedWordProblem.Geometry.RayBoundary
