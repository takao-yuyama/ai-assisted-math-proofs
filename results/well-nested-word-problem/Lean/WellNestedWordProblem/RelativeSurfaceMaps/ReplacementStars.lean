import WellNestedWordProblem.RelativeSurfaceMaps.RigidReplacement
import WNBassGermCoverage

/-! The retained edges at a copied vertex are whole orbits under its
vertex group. In a rigid copy the missing orbit is exactly its omitted
incidence, as seen at the representative vertex of the actual tree. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d}

/-- The range of the chosen matching on a specified incidence,
transported to the vertex type that owns the incidence. -/
def PartialMatching.retainedAt (M : PartialMatching d) {o : Orbit a} : Ports d o → Set (M.VertexCopy o)
  | .inl ⟨q, h⟩ => h ▸ Set.range (M.left q)
  | .inr ⟨q, h⟩ => h ▸ Set.range (M.right q)

namespace Placement

variable (B : Placement M)

theorem lifted_move_iff (g : G) (s : B.Sheet) (v w : V) :
    (B.lifted (B.action g s)).Adj (a.act g v) (a.act g w) ↔ (B.lifted s).Adj v w := by
  refine ⟨?_, B.lifted_move g s⟩
  intro h
  let _ := B.sheetAction
  have moved := B.lifted_move g⁻¹ (B.action g s) h
  have sheet : B.action g⁻¹ (B.action g s) = s := inv_smul_smul g s
  have back (u : V) : a.act g⁻¹ (a.act g u) = u := by rw [← act_mul, inv_mul_cancel, act_one]
  rwa [sheet, back, back] at moved

/-- The adjacency criterion on representative edges also holds for
the based germ at the representative vertex of its initial orbit. -/
theorem keeps_germ (no : NoInversion a) (o : Orbit a) (p : Ports d o) (x : M.VertexCopy o) :
    (B.lifted (B.frame (d.point o) (B.mark o x))).Adj (d.point o) (germ d o p).dst ↔
      x ∈ M.retainedAt p := by
  letI := vertexMulAction a
  letI := B.sheetAction
  rcases p with ⟨q, eq⟩ | ⟨q, eq⟩
  · subst o
    let r := representative d q
    let g := (coord d r.src)⁻¹
    let s := B.frame r.src (B.mark (sourceOrbit d q) x)
    have base : a.act g r.src = d.point (sourceOrbit d q) := reverse_location d r.src
    have sheet : B.action g s = B.frame (d.point (sourceOrbit d q)) (B.mark (sourceOrbit d q) x) := by
      exact (B.frame_move g r.src (B.mark _ x)).trans (congrArg (fun v => B.frame v (B.mark _ x)) base)
    have at_ := B.lifted_move_iff g s r.src r.dst
    rw [sheet, base] at at_
    exact at_.trans (B.left_retains no q x)
  · subst o
    let r := representative d q
    let g := (coord d r.dst)⁻¹
    let s := B.frame r.dst (B.mark (targetOrbit d q) x)
    have base : a.act g r.dst = d.point (targetOrbit d q) := reverse_location d r.dst
    have sheet : B.action g s = B.frame (d.point (targetOrbit d q)) (B.mark (targetOrbit d q) x) := by
      exact (B.frame_move g r.dst (B.mark _ x)).trans (congrArg (fun v => B.frame v (B.mark _ x)) base)
    have at_ := B.lifted_move_iff g s r.dst r.src
    rw [sheet, base] at at_
    exact at_.trans (B.right_retains no q x)

/-- Every neighbor of such a copied vertex is a translate, under
the full original vertex group, of a retained germ. -/
theorem kept_neighbors (no : NoInversion a) (o : Orbit a) (x : M.VertexCopy o) (y : V) :
    (B.lifted (B.frame (d.point o) (B.mark o x))).Adj (d.point o) y ↔
      ∃ (p : Ports d o) (_ : x ∈ M.retainedAt p) (h : Fix a (d.point o)), a.act h (germ d o p).dst = y := by
  let s := B.frame (d.point o) (B.mark o x)
  have move (p : Ports d o) (h : Fix a (d.point o)) :
      (B.lifted s).Adj (d.point o) (a.act h (germ d o p).dst) ↔
        (B.lifted s).Adj (d.point o) (germ d o p).dst := by
    have fixed : a.act (h : G) (d.point o) = d.point o := h.property
    have sheet : B.action h s = s := B.sheet_fixed _ h fixed s
    simpa only [sheet, fixed] using B.lifted_move_iff (h : G) s (d.point o) (germ d o p).dst
  constructor
  · intro adjacent
    obtain ⟨p, h, rfl⟩ := germ_cover d o y (B.lifted_le s adjacent)
    exact ⟨p, (B.keeps_germ no o p x).mp ((move p h).mp adjacent), h, rfl⟩
  · rintro ⟨p, keep, h, rfl⟩
    exact (move p h).mpr ((B.keeps_germ no o p x).mpr keep)

end Placement

variable (d) [Fintype (Orbit a)] [Fintype (EdgeClass a)]
variable (rigid : Orbit a → Prop) (R : Placement (replacement d rigid))

theorem replacement_retained_at (o : Orbit a) (p : Ports d o) (x : vertexCopies d rigid o) :
    x ∈ (replacement d rigid).retainedAt p ↔ x ∈ Set.range (atIncidence d rigid o p) := by
  rcases p with ⟨q, eq⟩ | ⟨q, eq⟩ <;> subst o <;> rfl

/-- The local star of a rigid copy consists of all translates of the
germs other than the chosen omitted incidence. -/
theorem replacement_rigid_neighbors (no : NoInversion a)
    (o : Orbit a) (h : rigid o) (x : vertexCopies d rigid o) (y : V) :
    (R.lifted (R.frame (d.point o) (R.mark o x))).Adj (d.point o) y ↔
      ∃ (p : Ports d o) (_ : (rigidCopies d rigid o h x).1 ≠ p) (g : Fix a (d.point o)),
        a.act g (germ d o p).dst = y := by
  rw [R.kept_neighbors no o x]
  have keeps (p : Ports d o) :
      x ∈ (replacement d rigid).retainedAt p ↔ (rigidCopies d rigid o h x).1 ≠ p :=
    (replacement_retained_at d rigid o p x).trans (atIncidence_rigid_iff d rigid o h p x)
  constructor
  · rintro ⟨p, keep, g, hit⟩
    exact ⟨p, (keeps p).mp keep, g, hit⟩
  · rintro ⟨p, keep, g, hit⟩
    exact ⟨p, (keeps p).mpr keep, g, hit⟩

/-- At a nonrigid vertex the replacement retains the entire star. -/
theorem replacement_whole_neighbors (no : NoInversion a)
    (o : Orbit a) (h : ¬ rigid o) (x : vertexCopies d rigid o) (y : V) :
    (R.lifted (R.frame (d.point o) (R.mark o x))).Adj (d.point o) y ↔ t.Adj (d.point o) y := by
  constructor
  · intro adj
    exact R.lifted_le _ adj
  · intro adj
    obtain ⟨p, g, hit⟩ := germ_cover d o y adj
    exact (R.kept_neighbors no o x y).mpr ⟨p, (replacement_retained_at d rigid o p x).mpr
      (atIncidence_whole_surjective d rigid o h p x), g, hit⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.keeps_germ
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.kept_neighbors
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_rigid_neighbors
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_whole_neighbors
