import WellNestedWordProblem.RelativeSurfaceMaps.RankRefinementTermination
import WNBassCylinderDegreeAtlas

namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance

variable {G V T : Type} [Group G] {t : Rooted V} {a : Action G V t} {ev : T → G}
variable (live : LiveEdges a) (cyclic : CyclicEdges a) (m : Marking ev)
variable (wp : IsWellNestedMCFL {w | read ev w = 1})
variable (v : V) (branch : ¬ Pruning.Terminal (Cylinders.tree t (direction live)) (.inl v))
local notation "C" => coreAction live cyclic m wp v branch

/-- The pruned tree of cylinders carries actual based peripheral
coordinates. Cyclic port degrees come from the real edge inclusions.
The only degree-one centers of the quotient have index greater than
one and thus at least two incident edges in the covering tree. -/
theorem physical_atlas (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (vs : FiniteOrbits a) (es : FiniteEdgeOrbits a) :
    ∃ A : Atlas (coreAction live cyclic m wp v branch),
      A.DistinctCenters ∧
      (∀ o : A.Old, ¬ IsMulCommutative (Fix C (A.domain.point o.val))) ∧
      (∀ c : A.Center, Nonempty (Ports A.domain c.val)) ∧
      ∀ c : A.Center, degree A c = 1 → Proper A c := by
  classical
  let d := connectedDomain C
  let sides := Cylinders.side live cyclic m wp v branch d
  have finite := core_finite live cyclic m wp v branch vs es
  let _ := finite_edge_classes finite.2
  obtain ⟨gen, span⟩ := rim_generators d (core_edges live cyclic m wp v branch tf).1
  have data (c : Residues.Circles sides) :=
    center_numbers live cyclic m wp v branch d tf gen span c
  choose root index positive sign spanning _ infinite physical using data
  let bit (c : Residues.Circles sides) (i : Ports d c.val) : Bool :=
    decide (valueAtPort d c.val gen i = (root c)^(index c i))
  have power (c : Residues.Circles sides) (i : Ports d c.val) :
      valueAtPort d c.val gen i = signed (bit c i) ((root c) ^ (index c i)) := by
    by_cases h : valueAtPort d c.val gen i = (root c)^(index c i)
    · simp [bit,signed,h]
    · have rev := (sign c i).resolve_left h
      simpa [bit,signed,h] using rev
  let A : Atlas C := {
    domain := d
    vertices := finite.1
    edges := finite.2
    no := core_noflip live cyclic m wp v branch
    side := sides
    alt := alternates live cyclic m wp v branch d
    gen := gen
    spans := span
    root := root
    infinite := fun c => (WNPlane.MapDirections.infinite_iff _).mp (infinite c)
    full := spanning
    edgeIndex := index
    positive := positive
    sign := bit
    power := power }
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x y sx sy g ne hx hy
    exact core_center_unique live cyclic m wp tf v branch d x y sx sy g ne hx hy
  · intro o
    have h : sideAt live v branch (d.point o.val) = true := o.property
    obtain ⟨w, eq⟩ := left_site live v branch h
    change ¬ IsMulCommutative (Fix C (d.point o.val))
    rw [old_fix live cyclic m wp v branch eq]
    exact core_nonabelian live m wp v branch eq
  · intro c
    obtain ⟨x,_,_⟩ := physical c
    exact ⟨x.1⟩
  · intro c num
    have sub : Subsingleton (Ports d c.val) := by
      apply Finite.card_le_one_iff_subsingleton.mp
      exact num.le
    have pick : Nonempty (Ports d c.val) := by
      obtain ⟨x,_,_⟩ := physical c
      exact ⟨x.1⟩
    obtain ⟨p⟩ := pick
    refine ⟨p,fun i => sub.elim i p,?_⟩
    by_contra! h
    obtain ⟨⟨i,ip⟩,⟨j,jp⟩,ne⟩ := physical c
    have same : i = j := sub.elim i j
    subst j
    have iBound : index c i ≤ 1 := by
      rw [sub.elim i p]
      exact h
    apply ne
    have fi : ip = jp := Fin.ext (by have := ip.isLt; have := jp.isLt; omega)
    exact congrArg (Sigma.mk i) fi

#print axioms physical_atlas
end WellNestedWordProblem.BassSerre.Cylinders
