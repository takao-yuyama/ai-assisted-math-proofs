import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexChamberSpecialCover
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedChamberHalfspaces
import WellNestedWordProblem.MalnormalSpecialQuotients.ExactEdgeVertexCovers

/-! A chamber development can be chosen so that its deck
group meets a marked boundary group in a prescribed subgroup. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T P : Type} [GroupLaw G] [Group P] {ev : T → G} {seeds : List (Set G)}
variable {S : Set (Vertices seeds)} {H : Subgroup G}
variable (disc : Discrete seeds)
variable (keeps : letI := vertexAction disc; ∀ (h : H) {x : Vertices seeds}, x∈S → h.val • x∈S)
local instance instMulActionOrientedWalls_wNMSQTChamberExactTraceDevelopments : MulAction G (OrientedWalls seeds) := orientedWallAction seeds

structure DevelopedChamber (D : Subgroup H) (root : S) where
  L : Type
  V : Type
  finiteL : Fintype L
  finiteV : Finite V
  E : L → L → Prop
  symm : ∀ a b, E a b → E b a
  ir : ∀ a, ¬E a a
  localModel : Local E V
  base : V
  groupChart : D ≃* loops localModel base
  siteChart : S ≃ sites localModel base
  based : siteChart root = baseSite localModel base
  isometric : ∀ x y, (metric localModel base).d (siteChart x) (siteChart y) =
    (regionDistance (principal seeds 1)).d x.val y.val
  moves : letI := dualSubsetAction disc H keeps
    ∀ (g : D) (x : S), (siteChart (g • x)).val = (groupChart g).val*(siteChart x).val

theorem chamber_contact_cover_passes_to_subgroup {N D : Subgroup H}
    (cover : ChamberContactCover (S:=S) H N) (leN : D ≤ N) :
    ChamberContactCover (S:=S) H D := by
  constructor
  · intro x y z u v w xy xz uv uw bits flips pair
    exact cover.equality xy xz uv uw bits flips (pair.refine leN)
  · intro x y z u v w xy xz uv uw bits flips pair
    exact cover.crossing xy xz uv uw bits flips (pair.refine leN)

set_option maxHeartbeats 1400000 in
theorem developed_chamber_of_contact_subgroup
    (cv : Convex (regionDistance (principal seeds 1)) S)
    (D : Subgroup H) (cover : ChamberContactCover (S:=S) H D)
    (degree : ∀ x : S, Finite {y : S // chamberAdj x y})
    (compact : letI := dualSubsetAction disc H keeps; Finite (Orbit D S))
    (root : S) (free : letI := dualSubsetAction disc H keeps; ∀ k : D, k • root=root → k=1) :
    Nonempty (DevelopedChamber disc keeps D root) := by
  classical
  let _ := dualSubsetAction disc H keeps
  let _ : Finite (Orbit D S) := compact
  let _ : Finite (ChamberLabels (S:=S) D) := chamber_wall_labels_finite D disc keeps degree compact
  let _ : Fintype (Sym2 (ChamberLabels (S:=S) D)) := Fintype.ofFinite _
  let Y := quotientLocal (localOfConvexChamber D cover cv) (chamber_local_equivariant D cover cv disc keeps)
  let p := point D root
  let ir := chamber_commutes_irrefl D cover
  obtain ⟨f,e,natural,projects,native⟩ := special_development_of_convex_chamber D cover cv disc keeps compact root free
  have read (x y : S) : chamberAdj x y ↔ (metric Y p).d (e x) (e y)=1 := by
    have positive (u v : S) (a : Sym2 (ChamberLabels (S:=S) D)) (h : signedChamberEdge D a true u v) :
        (metric Y p).d (e u) (e v)=1 := by
      have eq := (native a u v).mp h
      have path := (reaches Y p (e u)).reverse.append (reaches Y p (e v))
      rw [eq,inv_mul_cancel_left] at path
      let edge : ArtinDevelopedEdge Y p := ⟨a,⟨e u,e v,eq,positive_edge_of_path Y a path⟩⟩
      have count := developed_artin_metric_is_separator_count ir edge.2.initial edge.2.terminal
      rw [developed_artin_edge_crosses_its_wall edge,Set.ncard_singleton] at count
      exact count
    constructor
    · intro edge
      by_cases h : chamberSign D edge=true
      · exact positive x y _ ⟨edge,rfl,h⟩
      · rw [(metric Y p).symm]
        exact positive y x _ (reverse_signed_chamber_edge D cover ⟨edge,rfl,Bool.eq_false_of_not_eq_true h⟩)
    · intro step
      obtain ⟨a,d,⟨first,last⟩|⟨first,last⟩⟩ := developed_metric_unit_is_native_edge step
      · exact ((native a x y).mpr (first ▸ last ▸ d.advance)).choose
      · exact (((native a y x).mpr (first ▸ last ▸ d.advance)).choose).symm
  let k : loops Y p := ⟨(e root).val, by
    have path := reaches Y p (e root)
    rw [projects] at path
    exact path⟩
  let _ := Development.deck Y p
  let e' := e.trans (MulAction.toPerm k⁻¹)
  let f' := f.trans (MulAut.conj k⁻¹)
  have base : e' root=baseSite Y p := Subtype.ext (inv_mul_cancel k.val)
  have moves (g : D) (x : S) : (e' (g • x)).val = (f' g).val*(e' x).val := by
    change k.val⁻¹*(e (g • x)).val=(k.val⁻¹*(f g).val*(k.val⁻¹)⁻¹)*(k.val⁻¹*(e x).val)
    rw [natural]
    group
  refine ⟨{
    L := Sym2 (ChamberLabels (S:=S) D)
    V := Orbit D S
    finiteL := inferInstance
    finiteV := compact
    E := chamberCommutes D
    symm := chamber_commutes_symm D
    ir := ir
    localModel := Y
    base := p
    groupChart := f'
    siteChart := e'
    based := base
    moves := moves
    isometric := fun x y => ?_ }⟩
  exact (ArtinHull.translate_dist k.val⁻¹ (e x).val (e y).val).trans
    (developed_convex_chamber_chart_isometric cv e read x y)


include disc keeps in
set_option maxHeartbeats 1600000 in
theorem developed_chamber_with_exact_edge_trace
    (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (cv : Convex (regionDistance (principal seeds 1)) S)
    (bank : letI := vertexAction disc; HasOrbitBank H S)
    (D₀ : FiniteIndexNormalSubgroup H) (contact : ChamberContactCover (S:=S) H D₀.toSubgroup)
    (root : S) (free : letI := dualSubsetAction disc H keeps; ∀ k : D₀.toSubgroup, k • root=root → k=1)
    (φ : P →* H) (inj : Function.Injective φ) (K : Subgroup P) [K.FiniteIndex]
    (below : K.map φ ≤ D₀.toSubgroup) (sep : SubsetSeparable (K.map φ : Set H)) :
    ∃ D : Subgroup H, D.FiniteIndex ∧ D.comap φ=K ∧ Nonempty (DevelopedChamber disc keeps D root) := by
  let _ := vertexAction disc
  let _ := dualSubsetAction disc H keeps
  obtain ⟨D,index,toD₀,exact_⟩ := finite_index_subgroup_with_exact_edge_trace D₀ φ inj K below sep
  let _ := index
  obtain ⟨I,fI,roots,read⟩ := bank
  let _ : Finite I := fI
  let r (i : I) : S := ⟨roots i,by rw [←read]; exact ⟨i,1,one_smul _ _⟩⟩
  let _ : Finite (Orbit H S) := Finite.of_surjective (fun i=>point H (r i)) (by
    intro z
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
    have inside : x.val ∈ orbitBank H roots := read.symm ▸ x.property
    obtain ⟨i,g,move⟩ := inside
    exact ⟨i,Quotient.sound ⟨g⁻¹,Subtype.ext ((congrArg (g.val⁻¹ • ·) move.symm).trans
      (inv_smul_smul g.val _))⟩⟩)
  have degree (x : S) : Finite {y : S // chamberAdj x y} := by
    let B := {v : Vertices seeds | (dualGraph seeds).Adj x.val.val v.val}
    let _ : Finite B := (principal_dual_finite_neighbors disc family stabs x.val).to_subtype
    let into (y : {y : S // chamberAdj x y}) : B := ⟨y.val.val,y.property⟩
    exact Finite.of_injective into
      (fun u v eq=>Subtype.ext (Subtype.ext (congrArg (fun w : B=>w.val) eq)))
  have freeD (k : D) (fixed : k • root=root) : k=1 := by
    let k' : D₀.toSubgroup := ⟨k.val,toD₀ k.property⟩
    exact Subtype.ext (congrArg (fun k : D₀.toSubgroup=>k.val) (free k' fixed))
  exact ⟨D,index,exact_,developed_chamber_of_contact_subgroup disc keeps cv D
    (chamber_contact_cover_passes_to_subgroup contact toD₀) degree inferInstance root freeD⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.developed_chamber_with_exact_edge_trace
