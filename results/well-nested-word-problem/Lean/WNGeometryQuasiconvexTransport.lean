import WNGeometryBoundedCancellation

/-! Quantitative transport of quasiconvexity through left translations
and bounded Hausdorff distance in the same word metric. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

def SetConvex (D : Distance V) (S : Set V) (R : Nat) :=
  ∀ a : Arc D,a.first∈S → a.last∈S → ∀i≤a.n,∃s∈S,D.d (a.v i) s≤R

theorem close_arcs (C : Nat) (hyp : Rips.FourPoint D C) (a b : Arc D) (R : Nat)
    (beginning : D.d a.first b.first≤R) (finish : D.d a.last b.last≤R)
    (i : Nat) (hi:i≤a.n) : ∃j≤b.n,D.d (a.v i) (b.v j)≤3*R+C := by
  let j := min i b.n
  have hj : j≤b.n := Nat.min_le_right ..
  have t := D.triangle a.first b.first b.last
  have u := D.triangle a.first b.last a.last
  rw [a.endpoints,D.symm b.last a.last] at u
  rw [b.endpoints] at t
  have p := D.triangle (a.v i) a.first b.first
  rw [D.symm (a.v i) a.first,a.from_first i hi] at p
  have q := D.triangle (a.v i) a.last b.last
  rw [a.to_last i hi] at q
  have four := hyp (a.v i) (b.v j) b.first b.last
  rw [b.endpoints,b.to_last j hj,b.from_first j hj] at four
  exact ⟨j,hj,by dsimp [j] at four ⊢; omega⟩

theorem hausdorff (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C) (S T : Set V)
    (Q R : Nat) (qc : SetConvex D S Q)
    (toS : ∀t∈T,∃s∈S,D.d t s≤R) (toT : ∀s∈S,∃t∈T,D.d s t≤R) :
    SetConvex D T (Q+4*R+C) := by
  intro a h0 h1 i hi
  obtain ⟨s,hs,s0⟩ := toS _ h0
  obtain ⟨t,ht,s1⟩ := toS _ h1
  obtain ⟨b,b0,b1,bn⟩ := geo s t
  obtain ⟨j,hj,links⟩ := close_arcs C hyp a b R (b0 ▸ s0) (b1 ▸ s1) i hi
  obtain ⟨v,hv,dv⟩ := qc b (b0 ▸ hs) (b1 ▸ ht) j hj
  obtain ⟨w,hw,dw⟩ := toT v hv
  have edge := D.triangle (a.v i) (b.v j) v
  have last := D.triangle (a.v i) v w
  exact ⟨w,hw,by omega⟩

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

def translateArc (m : Marking ev) (g:G) (a : Arc (wordDistance m)) : Arc (wordDistance m) where
  n := a.n
  v i := g*a.v i
  iso i j h l := (MullerSchupp.CenterGeometry.dist_translate m.norm g (a.v i) (a.v j)).trans (a.iso i j h l)

theorem translate (m : Marking ev) (S : Set G) (Q : Nat) (qc : SetConvex (wordDistance m) S Q) (g:G) :
    SetConvex (wordDistance m) ((g*·) '' S) Q := by
  intro a h0 h1 i hi
  obtain ⟨s,hs,es⟩ := h0
  obtain ⟨t,ht,et⟩ := h1
  let b := translateArc m g⁻¹ a
  have b0 : b.first=s := by change g⁻¹*a.first=s; rw [←es]; group
  have b1 : b.last=t := by change g⁻¹*a.last=t; rw [←et]; group
  obtain ⟨v,hv,close⟩ := qc b (b0 ▸ hs) (b1 ▸ ht) i hi
  refine ⟨g*v,⟨v,hv,rfl⟩,?_⟩
  change (wordDistance m).d (g⁻¹*a.v i) v≤Q at close
  have eq := MullerSchupp.CenterGeometry.dist_translate m.norm g (g⁻¹*a.v i) v
  change (wordDistance m).d (g*(g⁻¹*a.v i)) (g*v)=(wordDistance m).d (g⁻¹*a.v i) v at eq
  simpa [eq] using (show (wordDistance m).d (g*(g⁻¹*a.v i)) (g*v)≤Q from eq ▸ close)

#print axioms hausdorff
#print axioms translate
end WellNestedWordProblem.Geometry.Quasiconvex
