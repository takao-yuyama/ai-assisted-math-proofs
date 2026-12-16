import WellNestedWordProblem.MalnormalSpecialQuotients.UniformTreeWallThickness

/-! Cocompactness of the vertex pieces along the support tree
gives uniform coarse transfer across all its actual edges. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))
variable (m : Marking ev)

theorem uniform_coarse_transfer_across_wall_edges (safe : WithoutInversions G X)
    (e : X.Dart) (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (H : Subgroup G) (S : Set V) (P : V → Set G)
    (equivariant : ∀ (h : H) (v : V) (x : G),h.val*x∈P (h.val • v) ↔ x∈P v)
    (pieceBank : letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
      ∀ v∈S,HasOrbitBank (H⊓MulAction.stabilizer G v) (P v))
    (hasPoints : ∀ v∈S,(P v).Nonempty)
    (edgeBank : letI := treeDartAction (G:=G) moves
      HasOrbitBank H {d : X.Dart | d.fst∈S ∧ d.snd∈S}) (R : ℕ) :
    ∃ B,∀ d : X.Dart,d.fst∈S → d.snd∈S →
      ∀ z∈edgeTransporters moves e d,NearSet (wordDistance m) (P d.fst) z R →
        NearSet (wordDistance m) (P d.snd) z B := by
  classical
  let _ := treeDartAction (G:=G) moves
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let D := wordDistance m
  have iso (g x y : G) : D.d (g • x) (g • y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  have proper (x : G) (r : ℕ) : {y : G | D.d y x≤r}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m x r).toFinset.finite_toSet.subset
    intro y hy
    apply List.mem_toFinset.mpr
    apply MullerSchupp.Treewidth.contains_ball m x y r
    exact (D.symm x y).le.trans hy
  have stabs (x : G) : Finite (MulAction.stabilizer G x) := by
    apply Finite.of_injective (fun _ : MulAction.stabilizer G x=>())
    intro g h _
    have take (y : MulAction.stabilizer G x) : y.val*x=x := y.property
    exact Subtype.ext (mul_right_cancel ((take g).trans (take h).symm))
  obtain ⟨I,finite,rep,read⟩ := edgeBank
  let _ : Finite I := finite
  let _ : Fintype I := Fintype.ofFinite I
  have reps (i : I) : (rep i).fst∈S ∧ (rep i).snd∈S := by
    have h : rep i∈orbitBank H rep := ⟨i,1,one_smul _ _⟩
    have inside : rep i∈{d : X.Dart | d.fst∈S ∧ d.snd∈S} := read ▸ h
    exact inside
  have localBound (i : I) : ∃ B,∀ z∈edgeTransporters moves e (rep i),
      NearSet D (P (rep i).fst) z R → NearSet D (P (rep i).snd) z B := by
    let d := rep i
    let L := edgeGroup G d.fst d.snd
    let K := H⊓MulAction.stabilizer G d.fst
    obtain ⟨a,ha⟩ := one d
    have edgeOrbit := edge_transporters_has_orbit_bank moves e safe d a ha
    have preserve (g : (L⊓K : Subgroup G)) {x : G} (hx : x∈P d.snd) : g.val • x∈P d.snd := by
      let h : H := ⟨g.val,g.property.2.1⟩
      have fix : h.val • d.snd=d.snd := g.property.1.2
      have inside := (equivariant h d.snd x).mpr hx
      rw [fix] at inside
      exact inside
    exact coarse_edge_transfer_of_orbit_banks iso proper stabs edgeOrbit (pieceBank _ (reps i).1)
      (hasPoints _ (reps i).2) preserve R
  choose B bounds using localBound
  refine ⟨Finset.univ.sup B,?_⟩
  intro d atLeft atRight z onEdge near
  have h : d∈orbitBank H rep := read.symm ▸ (show d∈{d : X.Dart | d.fst∈S ∧ d.snd∈S} from ⟨atLeft,atRight⟩)
  obtain ⟨i,h,rfl⟩ := h
  let x := h.val⁻¹*z
  have eq : h.val*x=z := mul_inv_cancel_left ..
  have atEdge : x∈edgeTransporters moves e (rep i) :=
    (edge_transporters_moves moves e h.val x (rep i)).mp (eq.symm ▸ onEdge)
  obtain ⟨y,hy,dist⟩ := near
  let u := h.val⁻¹*y
  have identifies : h.val*u=y := mul_inv_cancel_left ..
  have atU : u∈P (rep i).fst := (equivariant h (rep i).fst u).mp (identifies.symm ▸ hy)
  have nearRep : NearSet D (P (rep i).fst) x R := by
    refine ⟨u,atU,?_⟩
    have tr : D.d (h.val*x) (h.val*u)=D.d x u := iso h.val x u
    rw [eq,identifies] at tr
    exact tr.symm.trans_le dist
  obtain ⟨v,hv,dv⟩ := bounds i x atEdge nearRep
  refine ⟨h.val*v,(equivariant h (rep i).snd v).mpr hv,?_⟩
  have tr : D.d (h.val*x) (h.val*v)=D.d x v := iso h.val x v
  rw [eq] at tr
  exact tr.trans_le (dv.trans (Finset.le_sup (f:=B) (Finset.mem_univ i)))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.uniform_coarse_transfer_across_wall_edges
