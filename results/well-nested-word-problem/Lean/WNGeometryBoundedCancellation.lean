import WNGeometryOrdinaryHyperbolicity
import Mathlib.Data.Fintype.Basic

/-! Coarse intersections of subgroup neighbourhoods in a word metric,
and the bounded cancellation at a junction of two quasiconvex factors
with finite intersection. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking dist)
open WellNestedWordProblem.Geometry.TriangleCore
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

private theorem sum_bound (s : List Nat) (k : Nat) (h:k∈s) : k≤s.sum := by
  induction s with
  | nil => simp at h
  | cons v s ih =>
    rcases List.mem_cons.mp h with rfl|q
    · simp
    · have := ih q; simp; omega

private theorem shift_dist (m : Marking ev) (z x y : G) :
    (wordDistance m).d (z*x) (z*y)=(wordDistance m).d x y :=
  MullerSchupp.CenterGeometry.dist_translate m.norm z x y

private theorem norm_dist (m : Marking ev) (x y : G) :
    (wordDistance m).d 1 (x⁻¹*y)=(wordDistance m).d x y := by
  have eq := shift_dist m x 1 (x⁻¹*y)
  simpa using eq.symm

/-- For arbitrary subgroups, intersections of fixed-width neighbourhoods
are contained in a fixed-width neighbourhood of the subgroup intersection. -/
theorem coarse_intersection (m : Marking ev) (H J : Subgroup G) (r s : Nat) :
    ∃ R, ∀ x h j : G, h∈H → j∈J → (wordDistance m).d x h≤r → (wordDistance m).d x j≤s →
      ∃ v∈H⊓J,(wordDistance m).d x v≤R := by
  classical
  let D := wordDistance m
  let gap (d : G) := ∃a∈H,∃b∈J,a⁻¹*b=d
  let loc (d:G) := if p : gap d then p.choose else 1
  let pool := MullerSchupp.Treewidth.finiteBall m 1 (r+s)
  let rad := (pool.map (fun d => D.d 1 (loc d))).sum
  refine ⟨r+rad,?_⟩
  intro x h j hh hj hx hy
  change D.d x h≤r at hx
  change D.d x j≤s at hy
  let d := h⁻¹*j
  have hd : gap d := ⟨h,hh,j,hj,rfl⟩
  let a := loc d
  have sp : a∈H ∧ ∃b∈J,a⁻¹*b=d := by simpa [a,loc,hd] using hd.choose_spec
  obtain ⟨ha,b,hb,beq⟩ := sp
  have radius : D.d 1 d≤r+s := by
    rw [show D.d 1 d=D.d h j from norm_dist m h j]
    have t := D.triangle h x j
    rw [D.symm h x] at t
    omega
  have inside := MullerSchupp.Treewidth.contains_ball m 1 d (r+s) radius
  have cost : D.d 1 a≤rad := sum_bound _ _ (List.mem_map.mpr ⟨d,inside,rfl⟩)
  have id : h*a⁻¹ = j*b⁻¹ := by
    change a⁻¹*b=h⁻¹*j at beq
    calc h*a⁻¹ = h*(a⁻¹*b)*b⁻¹ := by group
         _ = j*b⁻¹ := by rw [beq]; group
  refine ⟨h*a⁻¹,⟨H.mul_mem hh (H.inv_mem ha),id ▸ J.mul_mem hj (J.inv_mem hb)⟩,?_⟩
  have near : D.d h (h*a⁻¹)=D.d 1 a := by
    have eq := shift_dist m (h*a⁻¹) a 1
    simpa [D,mul_assoc,(wordDistance m).symm a 1] using eq
  have t := D.triangle x h (h*a⁻¹)
  rw [near] at t
  change D.d x (h*a⁻¹)≤r+rad
  omega

def IsQuasiconvex (m : Marking ev) (H : Subgroup G) (r:Nat) :=
  ∀ a : Arc (wordDistance m),a.first∈H → a.last∈H → ∀i≤a.n,∃h∈H,(wordDistance m).d (a.v i) h≤r

theorem fellow {V : Type} {D : Distance V} {C : Nat} (hyp : Rips.FourPoint D C)
    (a b : Arc D) (eq : a.first=b.first) (t : Nat) (ha : t≤a.n) (hb : t≤b.n)
    (early : 2*t+D.d a.last b.last≤a.n+b.n) : D.d (a.v t) (b.v t)≤2*C := by
  have p := hyp (a.v t) b.last a.last a.first
  rw [D.symm a.last a.first,a.endpoints,a.to_last t ha,D.symm b.last a.first,eq,b.endpoints,
    ←eq,D.symm (a.v t) a.first,a.from_first t ha] at p
  have e := hyp (a.v t) (b.v t) b.last a.first
  rw [D.symm b.last a.first,eq,b.endpoints,D.symm (b.v t) b.first,b.from_first t hb,←eq,
    D.symm (a.v t) a.first,a.from_first t ha,D.symm b.last (b.v t),b.to_last t hb] at e
  omega

/-- A uniform upper bound on twice the Gromov product of any h in H
and j in J at the identity, derived from ordinary four-point geometry
and the actual finite intersection. -/
theorem bounded_cancellation (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J : Subgroup G) [Finite (H⊓J : Subgroup G)] {r s : Nat}
    (hH : IsQuasiconvex m H r) (hJ : IsQuasiconvex m J s) :
    ∃ K,∀ h∈H,∀j∈J,(wordDistance m).d 1 h+(wordDistance m).d 1 j≤(wordDistance m).d h j+K := by
  classical
  let D := wordDistance m
  obtain ⟨R,near⟩ := coarse_intersection m H J r (2*C+s)
  let _ := Fintype.ofFinite (H⊓J : Subgroup G)
  let all : List (H⊓J : Subgroup G) := Finset.univ.toList
  let B := (all.map (fun v => D.d 1 v.1)).sum
  let t := B+R+1
  refine ⟨2*t,?_⟩
  intro h hh j hj
  by_contra! bad
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic m 1 h
  obtain ⟨b,b0,b1,bn⟩ := OrdinaryHyperbolicity.geodesic m 1 j
  have ta := D.triangle 1 j h
  have tb := D.triangle 1 h j
  rw [D.symm j h] at ta
  change D.d h j+2*t < D.d 1 h+D.d 1 j at bad
  change a.n=D.d 1 h at an
  change b.n=D.d 1 j at bn
  have at1 : t≤a.n := by omega
  have at2 : t≤b.n := by omega
  have close := fellow hyp a b (a0.trans b0.symm) t at1 at2 (by rw [a1,b1]; change 2*t+D.d h j≤a.n+b.n; omega)
  obtain ⟨p,hp,dp⟩ := hH a (a0 ▸ H.one_mem) (a1 ▸ hh) t at1
  obtain ⟨q,hq,dq⟩ := hJ b (b0 ▸ J.one_mem) (b1 ▸ hj) t at2
  change D.d (a.v t) (b.v t)≤2*C at close
  change D.d (b.v t) q≤s at dq
  have tt := D.triangle (a.v t) (b.v t) q
  obtain ⟨v,hv,dv⟩ := near (a.v t) p q hp hq dp (by change D.d (a.v t) q≤2*C+s; omega)
  have bb : D.d 1 v≤B := sum_bound _ _ (List.mem_map.mpr ⟨⟨v,hv⟩,by simp [all],rfl⟩)
  have tt' := D.triangle 1 v (a.v t)
  rw [D.symm v (a.v t)] at tt'
  have reach : D.d 1 (a.v t)=t := by simpa [a0] using a.from_first t at1
  change D.d (a.v t) v≤R at dv
  rw [reach] at tt'
  change B+R+1≤_ at tt'
  omega

#print axioms coarse_intersection
#print axioms bounded_cancellation
end WellNestedWordProblem.Geometry.Quasiconvex
