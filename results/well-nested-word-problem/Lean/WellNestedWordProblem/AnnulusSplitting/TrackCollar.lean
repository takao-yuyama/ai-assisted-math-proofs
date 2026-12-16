import WellNestedWordProblem.AnnulusSplitting.TrackRescaling
import WellNestedWordProblem.AnnulusSplitting.TrackComponents

/-! The open height interval is a product of the half-level and an interval.
The interval coordinate is exactly the height, giving a transverse orientation. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackCollar : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable (S : Set (V × Geometry.Schreier.Vertex a))

private theorem continuous_inside_coord (i : V) :
    Continuous (fun p : CosetCover v a => p.1.val i * (cutValue S (vertexAt v a p i) : ℝ)) := by
  classical
  let f (x : V × Geometry.Schreier.Vertex a) : ℝ := if x.1 = i then cutValue S x else 0
  have eq : v.affineExtension f = fun p : CosetCover v a =>
      p.1.val i * (cutValue S (vertexAt v a p i) : ℝ) := by
    funext p
    unfold Voltage.affineExtension
    rw [Finset.sum_eq_single i]
    · simp [f,vertexAt]
    · intro j _ ne
      simp [f,ne]
    · simp
  rw [← eq]
  exact v.continuous_affineExtension f

private theorem continuous_rescaledBase :
    Continuous (fun z : cutInterior v a S × Ioo (0 : ℝ) 1 => rescaledBase v a S z.1 z.2) := by
  let original (z : cutInterior v a S × Ioo (0 : ℝ) 1) := z.1.val
  let t (z : cutInterior v a S × Ioo (0 : ℝ) 1) := z.2.val
  let h (z : cutInterior v a S × Ioo (0 : ℝ) 1) := height v a S (original z)
  have original_cont : Continuous original := continuous_subtype_val.comp continuous_fst
  have t_cont : Continuous t := continuous_subtype_val.comp continuous_snd
  have h_cont : Continuous h := (continuous_height v a S).comp original_cont
  have inside_scale := t_cont.div h_cont (fun z => z.1.property.1.ne')
  have outside_scale : Continuous (fun z => (1 - t z) / (1 - h z)) :=
    (continuous_const.sub t_cont).div (continuous_const.sub h_cont)
      (fun z => (sub_pos.mpr z.1.property.2).ne')
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have coord : Continuous (fun p : CosetCover v a => p.1.val i) :=
    (continuous_apply i).comp
      (continuous_subtype_val.comp (v.core (A := Geometry.Schreier.Vertex a)).continuous_proj)
  have whole := coord.comp original_cont
  have inside := (continuous_inside_coord v a S i).comp original_cont
  have both := (inside.mul inside_scale).add ((whole.sub inside).mul outside_scale)
  convert both using 1
  funext z
  rw [rescaleCoord_eq_sum]
  change _ = (original z).1.val i * (cutValue S (vertexAt v a (original z) i) : ℝ) * (t z / h z) +
    ((original z).1.val i - (original z).1.val i * (cutValue S (vertexAt v a (original z) i) : ℝ)) *
      ((1 - t z) / (1 - h z))
  ring

theorem continuous_rescaledPoint :
    Continuous (fun z : cutInterior v a S × Ioo (0 : ℝ) 1 => rescaledPoint v a S z.1 z.2) := by
  let original (z : cutInterior v a S × Ioo (0 : ℝ) 1) := z.1.val
  have original_cont : Continuous original := continuous_subtype_val.comp continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro z
  let Z := v.core (A := Geometry.Schreier.Vertex a)
  let i := Z.indexAt (original z).1
  let e := (Z.localTriv i).toOpenPartialHomeomorph
  let within := original ⁻¹' e.source
  have hz : z ∈ within := Z.mem_baseSet_at (original z).1
  have openWithin : IsOpen within := e.open_source.preimage original_cont
  have in_chart_cont : ContinuousOn
      (fun q : cutInterior v a S × Ioo (0 : ℝ) 1 =>
        e.symm (rescaledBase v a S q.1 q.2,(e (original q)).2)) within := by
    apply e.continuousOn_symm.comp
    · exact (continuous_rescaledBase v a S).continuousOn.prodMk
        (continuous_snd.comp_continuousOn
          (e.continuousOn.comp original_cont.continuousOn (fun _ h => h)))
    · intro q hq
      exact (Z.localTriv i).mem_target.mpr ((rescaledBase_mem_openStar v a S q.1 q.2 i).mpr hq)
  refine (in_chart_cont.congr ?_).continuousAt (openWithin.mem_nhds hz)
  intro q hq
  exact rescaledPoint_eq_in_chart v a S q.1 q.2 hq

private def halfHeight : Ioo (0 : ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩

private def levelInterior (p : halfLevel v a S) : cutInterior v a S :=
  ⟨p.val, show height v a S p.val ∈ Ioo (0 : ℝ) 1 from p.property.symm ▸ halfHeight.property⟩

private def toPair (p : cutInterior v a S) : halfLevel v a S × Ioo (0 : ℝ) 1 :=
  (⟨rescaledPoint v a S p halfHeight,height_rescaledPoint v a S p halfHeight⟩,
    ⟨height v a S p.val,p.property⟩)

private def fromPair (p : halfLevel v a S × Ioo (0 : ℝ) 1) : cutInterior v a S :=
  ⟨rescaledPoint v a S (levelInterior v a S p.1) p.2,
    rescaledPoint_mem_interior v a S (levelInterior v a S p.1) p.2⟩

/-- A two-sided product neighborhood of the geometric half-level. -/
def cutCollar : cutInterior v a S ≃ₜ halfLevel v a S × Ioo (0 : ℝ) 1 where
  toFun := toPair v a S
  invFun := fromPair v a S
  left_inv p := by
    apply Subtype.ext
    change rescaledPoint v a S ⟨rescaledPoint v a S p halfHeight,_⟩
      ⟨height v a S p.val,p.property⟩ = p.val
    rw [rescaledPoint_rescale, rescaledPoint_at_height]
  right_inv p := by
    let x := levelInterior v a S p.1
    apply Prod.ext
    · apply Subtype.ext
      change rescaledPoint v a S ⟨rescaledPoint v a S x p.2,_⟩ halfHeight = x.val
      rw [rescaledPoint_rescale]
      have parameter : halfHeight = (⟨height v a S x.val,x.property⟩ : Ioo (0 : ℝ) 1) :=
        Subtype.ext p.1.property.symm
      rw [parameter,rescaledPoint_at_height]
    · apply Subtype.ext
      exact height_rescaledPoint v a S x p.2
  continuous_toFun := by
    have f := (continuous_rescaledPoint v a S).comp
      (continuous_id.prodMk (continuous_const (y := halfHeight)))
    have g := (continuous_height v a S).comp
      (continuous_subtype_val : Continuous (Subtype.val : cutInterior v a S → CosetCover v a))
    exact (f.subtype_mk _).prodMk (g.subtype_mk _)
  continuous_invFun := by
    have f : Continuous (levelInterior v a S) := continuous_subtype_val.subtype_mk _
    exact ((continuous_rescaledPoint v a S).comp ((f.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem cutCollar_height (p : cutInterior v a S) : ((cutCollar v a S p).2 : ℝ) = height v a S p.val :=
  rfl

theorem cutCollar_center (p : halfLevel v a S) :
    ((cutCollar v a S).symm (p,halfHeight)).val = p.val := by
  let x := levelInterior v a S p
  have param : halfHeight = (⟨height v a S x.val,x.property⟩ : Ioo (0 : ℝ) 1) :=
    Subtype.ext p.property.symm
  change rescaledPoint v a S x halfHeight = x.val
  rw [param,rescaledPoint_at_height]


variable {S}

/-- The open neighborhood belonging to a component of the half-level. -/
def trackNeighborhood (C : (midpointGraph v a S).ConnectedComponent) : Set (cutInterior v a S) :=
  {p | ((cutCollar v a S p).1 : CosetCover v a) ∈ track v a C}

theorem isOpen_trackNeighborhood (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (C : (midpointGraph v a S).ConnectedComponent) : IsOpen (trackNeighborhood v a C) :=
  (isClopen_track_in_level v a dim C).2.preimage (continuous_fst.comp (cutCollar v a S).continuous)

/-- The product neighborhood restricts to each connected track. -/
def trackCollar (C : (midpointGraph v a S).ConnectedComponent) :
    trackNeighborhood v a C ≃ₜ track v a C × Ioo (0 : ℝ) 1 where
  toFun p := (⟨(cutCollar v a S p.val).1.val,p.property⟩,(cutCollar v a S p.val).2)
  invFun q :=
    ⟨(cutCollar v a S).symm (⟨q.1.val,q.1.property.1⟩,q.2), by
      change ((cutCollar v a S ((cutCollar v a S).symm (⟨q.1.val,q.1.property.1⟩,q.2))).1.val)
        ∈ track v a C
      rw [(cutCollar v a S).apply_symm_apply]
      exact q.1.property⟩
  left_inv p := Subtype.ext ((cutCollar v a S).symm_apply_apply p.val)
  right_inv q := by
    have roundTrip := (cutCollar v a S).apply_symm_apply
      ((⟨q.1.val,q.1.property.1⟩ : halfLevel v a S),q.2)
    have first := congrArg (fun p : halfLevel v a S × Ioo (0 : ℝ) 1 => p.1.val) roundTrip
    have last := congrArg (fun p : halfLevel v a S × Ioo (0 : ℝ) 1 => p.2) roundTrip
    exact Prod.ext (Subtype.ext first) last
  continuous_toFun := by
    have f := (cutCollar v a S).continuous.comp
      (continuous_subtype_val : Continuous (Subtype.val : trackNeighborhood v a C → cutInterior v a S))
    exact ((continuous_subtype_val.comp (continuous_fst.comp f)).subtype_mk _).prodMk (continuous_snd.comp f)
  continuous_invFun := by
    have f : Continuous (fun q : track v a C => (⟨q.val,q.property.1⟩ : halfLevel v a S)) :=
      continuous_subtype_val.subtype_mk _
    exact ((cutCollar v a S).symm.continuous.comp ((f.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem trackNeighborhood_contains {C : (midpointGraph v a S).ConnectedComponent} {p : CosetCover v a}
    (hp : p ∈ track v a C) :
    levelInterior v a S ⟨p,hp.1⟩ ∈ trackNeighborhood v a C := by
  let x := levelInterior v a S ⟨p,hp.1⟩
  have param : halfHeight = (⟨height v a S x.val,x.property⟩ : Ioo (0 : ℝ) 1) :=
    Subtype.ext hp.1.symm
  change rescaledPoint v a S x halfHeight ∈ track v a C
  rw [param,rescaledPoint_at_height]
  exact hp

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
