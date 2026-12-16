import WellNestedWordProblem.MalnormalSpecialQuotients.OriginalDualBoundaryCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.ProperOrbitBankIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformMalnormalOverlap
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualWallStabilizers

/-! Convex boundary banks of the principal dual remember their
tree incidences. This identifies the stabilizer of each bank
and the translates that can have unbounded overlap. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {seeds : List (Set G)}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds)
local notation "Bank" => (transverseDualBank project tree distinct included)
local notation "P" => (transverseDualProjection project tree distinct included)

include moves projectMoves in
theorem principal_boundary_bank_moves (g : G) (d : X.Dart) :
    letI := vertexAction disc
    g • Bank d = Bank (translateTreeDart moves g d) := by
  let _ := vertexAction disc
  let _ := germAction disc
  have move (h : G) (d₀ : X.Dart) :
      h • Bank d₀ ⊆ Bank (translateTreeDart moves h d₀) := by
    rintro _ ⟨_,⟨e,⟨left,right⟩,rfl⟩,rfl⟩
    exact ⟨h • e,⟨(transverse_projection_equivariant project tree distinct included moves projectMoves disc h e.base).trans
      (congrArg (h • ·) left),
      (transverse_projection_equivariant project tree distinct included moves projectMoves disc h e.tip).trans
        (congrArg (h • ·) right)⟩,rfl⟩
  refine Set.Subset.antisymm (move _ _) (fun x hx=>?_ )
  have rev : translateTreeDart moves g⁻¹ (translateTreeDart moves g d)=d :=
    Dart.ext _ _ (Prod.ext (inv_smul_smul _ _) (inv_smul_smul _ _))
  have atX := move g⁻¹ _ (Set.smul_mem_smul_set hx)
  rw [rev] at atX
  exact ⟨g⁻¹ • x,atX,smul_inv_smul _ _⟩

include moves projectMoves in
theorem has_orbit_bank_of_boundary_translate
    (g : G) (d : X.Dart) (family : LocalFamily seeds) :
    letI := vertexAction disc
    HasOrbitBank ((edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom) (g • Bank d) := by
  let _ := vertexAction disc
  obtain ⟨I,finite,basis,read⟩ := transverse_dual_bank_orbit_bank project tree distinct included moves projectMoves disc family d
  exact ⟨I,finite,(fun i=>g • basis i),(translate_orbit_bank _ basis g).trans (congrArg (g • ·) read)⟩

private theorem finite_of_bank_and_finite_group
    {A : Set (Vertices seeds)} (H : Subgroup G) [Finite H]
    (B : letI := vertexAction disc; HasOrbitBank H A) : A.Finite := by
  let _ := vertexAction disc
  obtain ⟨I,fI,r,read⟩ := B
  let _ : Finite I := fI
  apply (Set.finite_range (fun x : I × H=>x.2.val • r x.1)).subset
  rw [←read]
  rintro _ ⟨i,g,rfl⟩
  exact ⟨(i,g),rfl⟩

include moves projectMoves in
private theorem boundary_bank_infinite
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (d : X.Dart) (large : Infinite (edgeGroup G d.fst d.snd)) (nonempty : (Bank d).Nonempty) :
    ¬ (Bank d).Finite := by
  let _ := vertexAction disc
  let _ := large
  intro finite
  obtain ⟨x,inside⟩ := nonempty
  let _ := finite.to_subtype
  let _ (y : Bank d) : Finite {g : G // g • x=y.val} :=
    (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters x y.val (stabs x)).to_subtype
  have stays (h : edgeGroup G d.fst d.snd) : h.val • x ∈ Bank d := by
    have atD : translateTreeDart moves h.val d = d := Dart.ext _ _ (Prod.ext h.property.1 h.property.2)
    have near := Set.smul_mem_smul_set (a:=h.val) inside
    rwa [principal_boundary_bank_moves tree moves project projectMoves distinct included disc h.val d,atD] at near
  let into (g : edgeGroup G d.fst d.snd) : Σ y : Bank d,{g : G // g • x=y.val} :=
    ⟨⟨g.val • x,stays g⟩,g.val,rfl⟩
  have finiteGroup : Finite (edgeGroup G d.fst d.snd) :=
    Finite.of_injective into (fun _ _ eq=>Subtype.ext
      (congrArg (fun z : Σ y : Bank d,{g : G // g • x=y.val}=>z.2.val) eq))
  let _ := finiteGroup
  exact not_finite (edgeGroup G d.fst d.snd)

include moves projectMoves in
set_option maxHeartbeats 1000000 in
theorem transverse_boundary_banks_injective
    (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (cross : ∀ (a b : X.Dart), Cross G a.fst a.snd b.fst b.snd)
    (apart : ∀ (d : X.Dart) (g : G), Infinite (edgeGroup G d.fst d.snd ⊓
      (edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G d.fst d.snd)
    (large : ∀ d : X.Dart, Infinite (edgeGroup G d.fst d.snd))
    (nonempty : ∀ d : X.Dart, (Bank d).Nonempty) :
    Function.Injective Bank := by
  let _ := vertexAction disc
  intro a b eq
  obtain ⟨x,hx⟩ := nonempty a
  have first : a.fst=b.fst :=
    (transverse_dual_bank_in_chamber project tree distinct included a hx).symm.trans
      (transverse_dual_bank_in_chamber project tree distinct included b (eq ▸ hx))
  have both := intersect_orbit_banks_of_finite_stabilizers stabs
    (transverse_dual_bank_orbit_bank project tree distinct included moves projectMoves disc family a)
    (transverse_dual_bank_orbit_bank project tree distinct included moves projectMoves disc family b)
  have common : Infinite (edgeGroup G a.fst a.snd ⊓ edgeGroup G b.fst b.snd : Subgroup G) := by
    by_contra no
    let _ := not_infinite_iff_finite.mp no
    have finite := finite_of_bank_and_finite_group disc _ both
    rw [←eq,Set.inter_self] at finite
    exact boundary_bank_infinite tree moves project projectMoves distinct included disc stabs a (large a) (nonempty a) finite
  obtain ⟨f,s⟩|⟨f,s⟩ := infinite_intersection_same_unoriented_edge (apart a) (cross a b) common
  · exact Dart.ext _ _ (Prod.ext f.symm s.symm)
  · exact (a.adj.ne (first.trans f)).elim

include moves projectMoves in
theorem transverse_boundary_bank_stabilizer
    (inj : Function.Injective Bank) (d : X.Dart) :
    letI := vertexAction disc
    MulAction.stabilizer G (Bank d) = edgeGroup G d.fst d.snd := by
  let _ := vertexAction disc
  ext g
  rw [MulAction.mem_stabilizer_iff,principal_boundary_bank_moves tree moves project projectMoves distinct included disc]
  constructor
  · intro eq
    have read := inj eq
    exact ⟨congrArg (fun e : X.Dart=>e.fst) read,congrArg (fun e : X.Dart=>e.snd) read⟩
  · rintro ⟨first,last⟩
    exact congrArg Bank (Dart.ext _ _ (Prod.ext first last))


include disc in
theorem transverse_boundary_bank_nonempty
    (d : X.Dart) (side : (transverseTrace project d).Nonempty)
    (opposite : (transverseTrace project d.symm).Nonempty) :
    (Bank d).Nonempty := by
  rw [transverse_dual_bank_eq_oriented_bank project tree distinct included]
  apply principal_wall_bank_nonempty_of_proper_halfspace disc ⟨transverseTrace project d,included d⟩ side
  change (transverseTrace project d)ᶜ.Nonempty
  rwa [←transverse_trace_reverse project tree d]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_boundary_banks_injective
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_boundary_bank_stabilizer
