import WNGeometryHexagonIntegral
import WNGeometryRips

/-! From slimness of actual geodesic triangles to the four-point
inequality for the very same integer word metric. -/
namespace WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

namespace Arc
theorem from_first (a : Arc D) (i) (hi:i≤a.n) : D.d a.first (a.v i)=i := by
  simpa [first] using a.iso 0 i (Nat.zero_le _) hi

theorem to_last (a : Arc D) (i) (hi:i≤a.n) : D.d (a.v i) a.last=a.n-i :=
  a.iso i a.n hi (le_refl _)

theorem endpoints (a : Arc D) : D.d a.first a.last=a.n := a.from_first _ (le_refl _)

private theorem near_equal_time (a b : Arc D) (root : a.first=b.first)
    (i j r : Nat) (hi : i≤a.n) (hi' : i≤b.n) (hj : j≤b.n) (close : D.d (a.v i) (b.v j)≤r) :
    D.d (a.v i) (b.v i)≤2*r := by
  have p := D.triangle a.first (a.v i) (b.v j)
  have t := D.triangle b.first (b.v j) (a.v i)
  rw [a.from_first i hi,root,b.from_first j hj] at p
  rw [b.from_first j hj,←root,a.from_first i hi,D.symm (b.v j) (a.v i)] at t
  have s := D.triangle (a.v i) (b.v j) (b.v i)
  by_cases h : j ≤ i
  · rw [b.iso j i h hi'] at s; omega
  · rw [D.symm (b.v j) (b.v i),b.iso i j (by omega) hj] at s; omega
end Arc

private theorem fellow (geo : Geodesic D) {C : Nat} (est : PolygonEstimate D C)
    (a b : Arc D) (root : a.first=b.first) (i r : Nat) (hr : r=120*(C+1))
    (hi : i≤a.n) (hi' : i≤b.n) (early : 2*(i+r)+D.d a.last b.last<a.n+b.n) :
    D.d (a.v i) (b.v i)≤2*r := by
  obtain ⟨c,c0,c1,cn⟩ := geo a.last b.last
  have away (j) (hj:j≤c.n) : r≤D.d (a.v i) (c.v j) := by
    have t := D.triangle a.first (a.v i) (c.v j)
    rw [a.from_first i hi] at t
    have s := D.triangle a.first (c.v j) a.last
    rw [a.endpoints,←c0,D.symm (c.v j) c.first,c.from_first j hj] at s
    have u := D.triangle a.first (c.v j) b.last
    rw [←c1,c.to_last j hj] at u
    have eq : D.d a.first c.last=b.n := by rw [root,c1,b.endpoints]
    rw [eq] at u
    omega
  classical
  by_cases witness : ∃j≤b.n,D.d (a.v i) (b.v j)≤r
  · obtain ⟨j,hj,h⟩ := witness
    exact Arc.near_equal_time a b root i j r hi hi' hj h
  · have no (j) (hj : j≤b.n) : r≤D.d (a.v i) (b.v j) := by
      have h : ¬D.d (a.v i) (b.v j)≤r := fun h => witness ⟨j,hj,h⟩
      omega
    let q : Core D (a.v i) (10*(C+1)) (120*(C+1)) := {
      a := a
      b := c
      c := b.rev
      t := i
      ht := hi
      mark := rfl
      farB j h := hr ▸ away j h
      farC j _ := hr ▸ no (b.n-j) (Nat.sub_le ..)
      ab := by rw [c0,D.refl]; omega
      bc := by rw [Arc.rev_first,c1,D.refl]; omega
      ca := by rw [Arc.rev_last,root,D.refl]; omega }
    exact (uniform_slim geo C est _ q).elim

/-- A common initial portion of each pair of geodesics with the same
origin gives the four-point inequality. -/
private theorem four_point_of_fellow (geo : Geodesic D) (r : Nat)
    (compare : ∀ (a b : Arc D), a.first=b.first → ∀ i, i≤a.n → i≤b.n →
      2*(i+r)+D.d a.last b.last<a.n+b.n → D.d (a.v i) (b.v i)≤2*r) :
    Rips.FourPoint D (6*r+2) := by
  intro x z b o
  obtain ⟨A,A0,A1,an⟩ := geo o x
  obtain ⟨B,B0,B1,bn⟩ := geo o b
  obtain ⟨E,E0,E1,en⟩ := geo o z
  let X := D.d x b
  let Z := D.d b z
  let M := min (A.n+B.n-X) (B.n+E.n-Z)
  let t := (M-2*r-1)/2
  have ax : X≤A.n+B.n := by
    have v := D.triangle x o b
    simpa [X,an,bn,D.symm x o] using v
  have bz : Z≤B.n+E.n := by
    have v := D.triangle b o z
    simpa [Z,bn,en,D.symm b o] using v
  have oa := D.triangle o b x
  have ob := D.triangle o x b
  have oe := D.triangle o b z
  have bo := D.triangle o z b
  rw [D.symm b x,←an,←bn] at oa
  rw [←an,←bn] at ob
  rw [←bn,←en] at oe
  rw [D.symm z b,←en,←bn] at bo
  change A.n≤B.n+X at oa
  change B.n≤A.n+X at ob
  change E.n≤B.n+Z at oe
  change B.n≤E.n+Z at bo
  have h1 : M≤A.n+B.n-X := Nat.min_le_left .. 
  have h2 : M≤B.n+E.n-Z := Nat.min_le_right .. 
  have ts : t≤A.n ∧ t≤B.n ∧ t≤E.n := by dsimp [t]; omega
  have final : D.d x z+2*t≤A.n+E.n+4*r := by
    by_cases small : M≤2*r
    · have e := D.triangle x o z
      rw [D.symm x o,←an,←en] at e
      dsimp [t]; omega
    · have p := compare A B (A0.trans B0.symm) t ts.1 ts.2.1 (by rw [A1,B1]; change 2*(t+r)+X<_; dsimp [t]; omega)
      have q := compare B E (B0.trans E0.symm) t ts.2.1 ts.2.2 (by rw [B1,E1]; change 2*(t+r)+Z<_; dsimp [t]; omega)
      have v := D.triangle x (A.v t) (B.v t)
      have u := D.triangle x (B.v t) (E.v t)
      have w := D.triangle x (E.v t) z
      rw [←A1,D.symm A.last (A.v t),A.to_last t ts.1] at v
      rw [←E1,E.to_last t ts.2.2] at w
      rw [A1] at v
      rw [E1] at w
      omega
  rw [D.symm b o,←bn,D.symm z o,←en,D.symm x o,←an]
  change D.d x z+B.n≤max (X+E.n) (A.n+Z)+(6*r+2)
  dsimp [t,M] at final
  omega

def SlimTriangles (D : Distance V) (r : Nat) :=
  ∀ (a b c : Arc D), a.first=b.first → a.last=c.first → b.last=c.last →
    ∀ i≤a.n, (∃ j≤b.n, D.d (a.v i) (b.v j)≤r) ∨ (∃ j≤c.n, D.d (a.v i) (c.v j)≤r)

/-- Uniform slimness of ordinary geodesic triangles implies a
four-point inequality for the same geodesic distance. -/
theorem four_point_of_slim (geo : Geodesic D) (r : Nat) (slim : SlimTriangles D r) :
    Rips.FourPoint D (6*r+2) := by
  apply four_point_of_fellow geo r
  intro a b root i hi hb early
  obtain ⟨c,c0,c1,cn⟩ := geo a.last b.last
  rcases slim a b c root c0.symm c1.symm i hi with ⟨j,hj,near⟩|⟨j,hj,near⟩
  · exact Arc.near_equal_time a b root i j r hi hb hj near
  · have p := D.triangle a.first (a.v i) (c.v j)
    rw [a.from_first i hi] at p
    have s := D.triangle a.first (c.v j) a.last
    rw [a.endpoints,←c0,D.symm (c.v j) c.first,c.from_first j hj] at s
    have t := D.triangle a.first (c.v j) b.last
    rw [←c1,c.to_last j hj] at t
    have eq : D.d a.first c.last=b.n := by rw [root,c1,b.endpoints]
    rw [eq] at t
    omega

/-- Geodesic hexagon integral bounds imply the ordinary four-point
inequality. The constants also cover paths with repeated endpoints. -/
theorem four_point_of_integral (geo : Geodesic D) (C : Nat) (est : PolygonEstimate D C) :
    Rips.FourPoint D (6*(120*(C+1))+2) :=
  four_point_of_fellow geo _ (fun a b root i => fellow geo est a b root i _ rfl)

#print axioms four_point_of_slim
#print axioms four_point_of_integral
end WellNestedWordProblem.Geometry.TriangleCore
