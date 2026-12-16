import WNGeometrySchreierTests

/-! Outside one finite set, the side of the boundary seen from a
minimal representative is constant across each Schreier edge. Rays to
both sides project to proper paths with different eventual colours. -/
namespace WellNestedWordProblem.Geometry.Schreier
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem schreier_colors (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>g^n)) (neg:Shadows m (repr q) (fun n=>g⁻¹^n))
    (S:BoundarySides p q) (stable:∀j:Int,∀x,(boundaryAction m C hyp (g^j)) x∈S.left ↔ x∈S.left) :
    ∃(F:Set (Vertex g)) (col:Vertex g→Prop),F.Finite ∧
      (∀u∉F,∀v,Adj g ev u v → (col u ↔ col v)) ∧
      ∀s∈({p,q}:Set _)ᶜ,∀D:Nat,∃N:Nat,∀n,N≤n →
        D≤(wordDistance m).d 1 (normal m g (vertex g ((repr s).pt n))) ∧
        (s∈S.left ↔ col (vertex g ((repr s).pt n))) := by
  let O := wordDistance m; let X := Boundary O (1:G)
  have unbounded : Unbounded m := by
    intro R; obtain ⟨n,far⟩ := powers_diverge m inj R; exact ⟨g^n,far n le_rfl⟩
  choose σ hit using visual m C hyp unbounded
  let Q:=4*C
  obtain ⟨K,add⟩ := orbit_additive m p inj pos
  obtain ⟨B,align⟩ := bounded_edge_lift m C hyp inj K add
  obtain ⟨r,D,compact,inside,seen⟩ := compact_directions m C hyp inj pos neg σ Q hit
  obtain ⟨k,test⟩ := uniform_sides m C hyp S compact inside
  let L := max r (k+(2*Q+2*1+4*B+3*C))
  let F := {v:Vertex g | O.d 1 (normal m g v)≤L}
  let colour (v:Vertex g) := σ (normal m g v)∈S.left
  refine ⟨F,colour,finite_ball m g L,?_,?_⟩
  · intro u out v edge
    obtain ⟨j,bound,near⟩ := align u v edge
    let x:=normal m g u; let y:=normal m g v
    have high:L<O.d 1 x := Nat.lt_of_not_ge out
    have inD := seen u ((Nat.le_max_left ..).trans high.le)
    have chk := translated_checkpoint m C hyp (g^j) x y (σ x) (σ y) B 1 Q k bound near (hit x) (hit y)
      ((Nat.le_max_right ..).trans high.le)
    exact (test _ inD _ chk).trans (stable j _)
  · intro s hs d
    have nei : s≠p ∧ s≠q := by simpa using hs
    obtain ⟨B,project⟩ := projected_ray m C hyp nei.1 nei.2 pos neg
    obtain ⟨k,probe⟩ := uniform_sides m C hyp S (isCompact_singleton (x:=s)) (singleton_subset_iff.mpr hs)
    let N:=max (d+B) (k+(2*Q+2*0+4*B+3*C))
    refine ⟨N,?_⟩
    intro n high
    let x := (repr s).pt n
    let u := vertex g x
    let y := normal m g u
    obtain ⟨j,aligned⟩ := (same_coset g y x).mp (normal_coset m g u)
    let h := g^j
    have radius : O.d 1 x=n := (repr s).rad n
    have short : O.d 1 y≤n := (minimal m g u x rfl).trans radius.le
    have equal : O.d h x=O.d 1 y := by rw [aligned]; simpa [h] using translated m (g^j) 1 y
    have bounded : O.d 1 h≤B := project n j (equal.le.trans short)
    have path := O.triangle 1 h x; rw [equal,radius] at path
    have room : d+B≤n := (Nat.le_max_left ..).trans high
    have close : O.d x (h*y)≤0 := by rw [←aligned]; exact (O.refl x).le
    have atRay : O.d x ((repr s).pt (O.d 1 x))≤Q := by rw [radius]; exact (O.refl x).le.trans (Nat.zero_le _)
    have reach : k+(2*Q+2*0+4*B+3*C)≤O.d 1 x := radius ▸ (Nat.le_max_right ..).trans high
    have chk:=translated_checkpoint m C hyp h x y s (σ y) B 0 Q k bounded close atRay (hit y) reach
    refine ⟨?_,(probe s rfl _ chk).trans (stable j _)⟩
    change d≤O.d 1 y
    omega

#print axioms schreier_colors
end WellNestedWordProblem.Geometry.Schreier
