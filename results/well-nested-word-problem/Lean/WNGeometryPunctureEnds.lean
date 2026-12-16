import WNGeometryPunctures
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Bowditch's local cut point condition counts the Freudenthal ends of
the punctured compactum. Here an end is a nested choice of connected
components outside each compact set missing the puncture. -/
namespace WellNestedWordProblem.Geometry.PunctureEnds
open Set Topology
variable {X : Type}
section
variable [TopologicalSpace X]

abbrev Obstacle (p : X) := {K : Set X // IsCompact K ∧ p∉K}

def outside {p : X} (K : Obstacle p) : Set X := (K.val)ᶜ \ {p}

structure EndAt (p : X) where
  side : Obstacle p → Set X
  component : ∀ K, ∃ z∈outside K, side K=connectedComponentIn (outside K) z
  nested : ∀ K L, K.val⊆L.val → side L ⊆ side K

end
variable [MetricSpace X]

private structure Approach (p x : X) (U : Set X) where
  g : ℝ → X
  continuous : Continuous g
  start : g 0=x
  b : ℝ
  positive : 0<b
  stop : g b=p
  before : ∀ s, s∈Ico 0 b → g s∈U \ {p}

/-- Stop a path the first time it hits the puncture, so that all earlier
points are in its complement. -/
private theorem approach_of_path {x p : X} {U : Set X} (ne : x≠p) (j : JoinedIn U x p) :
    Nonempty (Approach p x U) := by
  obtain ⟨g,inc⟩ := j
  let S := Icc (0:ℝ) 1 ∩ g.extend ⁻¹' {p}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage g.continuous_extend)
  obtain ⟨b,mem,minimal⟩ := compact.exists_isLeast (show S.Nonempty from ⟨1,⟨by norm_num,le_rfl⟩,g.extend_one⟩)
  have hit : g.extend b=p := mem.2
  have pos : 0<b := by
    have nz : b≠0 := by rintro rfl; exact ne (g.extend_zero.symm.trans hit)
    exact lt_of_le_of_ne mem.1.1 nz.symm
  refine ⟨⟨g.extend,g.continuous_extend,g.extend_zero,b,pos,hit,?_⟩⟩
  intro s hs
  have par : s∈Icc (0:ℝ) 1 := ⟨hs.1,le_trans hs.2.le mem.1.2⟩
  refine ⟨?_,fun eq => (not_le_of_gt hs.2) (minimal ⟨par,eq⟩)⟩
  exact (g.extend_extends' ⟨s,par⟩) ▸ inc ⟨s,par⟩

private theorem threshold {x p : X} {U : Set X} (A : Approach p x U) (K : Obstacle p) :
    ∃ t, 0≤t ∧ t<A.b ∧ ∀ s∈Ioo t A.b, A.g s∈outside K := by
  have openPre := K.property.1.isClosed.isOpen_compl.preimage A.continuous
  have mem : A.b ∈ A.g ⁻¹' K.valᶜ := by simpa [A.stop] using K.property.2
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp openPre _ mem
  let t := max 0 (A.b-ε/2)
  have tb : t<A.b := max_lt A.positive (by linarith)
  refine ⟨t,le_max_left ..,tb,?_⟩
  intro s hs
  have far : A.g s∈K.valᶜ := by
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have h := le_max_right (0:ℝ) (A.b-ε/2)
    have hl : max 0 (A.b-ε/2)<s := hs.1
    constructor <;> linarith [hs.2]
  exact ⟨far,(A.before s ⟨le_trans (le_max_left ..) hs.1.le,hs.2⟩).2⟩

private noncomputable def time {x p : X} {U : Set X} (A : Approach p x U) (K : Obstacle p) : ℝ :=
  (threshold A K).choose

private noncomputable def sample (a b : ℝ) := (a+b)/2

private theorem sample_mem {a b : ℝ} (lt : a<b) : sample a b ∈ Ioo a b := by
  dsimp [sample]; constructor <;> linarith

private noncomputable def side {x p : X} {U : Set X} (A : Approach p x U) (K : Obstacle p) :=
  connectedComponentIn (outside K) (A.g (sample (time A K) A.b))

private theorem tail_side {x p : X} {U : Set X} (A : Approach p x U) (K : Obstacle p) :
    A.g '' Ioo (time A K) A.b ⊆ side A K := by
  obtain ⟨_,sm,safe⟩ := (threshold A K).choose_spec
  have conn : IsPreconnected (A.g '' Ioo (time A K) A.b) := isPreconnected_Ioo.image A.g A.continuous.continuousOn
  exact conn.subset_connectedComponentIn (mem_image_of_mem _ (sample_mem sm)) (image_subset_iff.mpr safe)

private noncomputable def along {x p : X} {U : Set X} (A : Approach p x U) : EndAt p where
  side := side A
  component K := ⟨_,(threshold A K).choose_spec.2.2 _ (sample_mem (threshold A K).choose_spec.2.1),rfl⟩
  nested K L sub := by
    have Kt := (threshold A K).choose_spec.2.1
    have Lt := (threshold A L).choose_spec.2.1
    let s := sample (max (time A K) (time A L)) A.b
    have high := sample_mem (max_lt Kt Lt)
    have hK : A.g s∈side A K := tail_side A K
      (mem_image_of_mem _ ⟨lt_of_le_of_lt (le_max_left ..) high.1,high.2⟩)
    have hL : A.g s∈side A L := tail_side A L
      (mem_image_of_mem _ ⟨lt_of_le_of_lt (le_max_right ..) high.1,high.2⟩)
    rw [show side A L=connectedComponentIn (outside L) (A.g s) from connectedComponentIn_eq hL,
      show side A K=connectedComponentIn (outside K) (A.g s) from connectedComponentIn_eq hK]
    exact connectedComponentIn_mono _ (fun z ⟨zl,ne⟩ => ⟨fun zk => zl (sub zk),ne⟩)

private theorem has_start {x p : X} {U : Set X} (A : Approach p x U) (K : Obstacle p)
    (eq : outside K=U \ {p}) : x∈(along A).side K := by
  obtain ⟨lo,hi,_⟩ := (threshold A K).choose_spec
  have sampleIn := sample_mem hi
  have conn : IsPreconnected (A.g '' Ico 0 A.b) := isPreconnected_Ico.image A.g A.continuous.continuousOn
  have sub : A.g '' Ico 0 A.b ⊆ outside K := by rw [eq]; exact image_subset_iff.mpr A.before
  have main := conn.subset_connectedComponentIn
    (mem_image_of_mem _ (show sample (time A K) A.b ∈ Ico 0 A.b from ⟨le_trans lo sampleIn.1.le,sampleIn.2⟩)) sub
  change x∈side A K
  exact main ⟨0,⟨le_rfl,A.positive⟩,A.start⟩

/-- A disconnected puncture of a connected open neighbourhood gives two
distinct ends of the punctured compactum, in the inverse-limit definition. -/
theorem ends_at_local_cut [CompactSpace X] [LocallyPathConnectedSpace X] {U : Set X}
    (openU : IsOpen U) (conn : IsConnected U) (p : X) (hp : p∈U) (cut : ¬IsPreconnected (U \ {p})) :
    ∃ e f : EndAt p, e≠f := by
  classical
  let D := U \ {p}
  change ¬IsPreconnected D at cut
  have nonemptyD : D.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun empty => cut (by rw [empty]; exact isPreconnected_empty))
  obtain ⟨x,hx⟩ := nonemptyD
  obtain ⟨y,hy,other⟩ : ∃ y∈D, y∉connectedComponentIn D x := by
    by_contra! same
    apply cut
    rw [← Subset.antisymm (connectedComponentIn_subset D x) same]
    exact isPreconnected_connectedComponentIn
  have paths := openU.isConnected_iff_isPathConnected.mp conn
  obtain ⟨A⟩ := approach_of_path hx.2 (paths.joinedIn x hx.1 p hp)
  obtain ⟨B⟩ := approach_of_path hy.2 (paths.joinedIn y hy.1 p hp)
  let K : Obstacle p := ⟨Uᶜ,openU.isClosed_compl.isCompact,fun out => out hp⟩
  have comp : outside K=D := by simp [outside,K,D]
  refine ⟨along A,along B,?_⟩
  intro same
  have hx' := has_start A K comp
  have hy' := has_start B K comp
  rw [←same] at hy'
  obtain ⟨b,_,identify⟩ := (along A).component K
  rw [identify,comp] at hx' hy'
  exact other (connectedComponentIn_eq hx' ▸ hy')

/-- One of the specified poles itself supplies the two ends. -/
theorem two_ends_at_a_pole [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [LocallyPathConnectedSpace X] {D : Set X} (count : D.Countable) (td : IsTotallyDisconnected Dᶜ) :
    ∃ p∈D, ∃ e f : EndAt p, e≠f := by
  obtain ⟨p,pd,U,ou,c,hp,cut⟩ := Punctures.local_cut_in_countable_poles count td
  exact ⟨p,pd,ends_at_local_cut ou c p hp cut⟩

/-- The conclusion concerning a rigid boundary obtained from the
intersection with the countably many translated peripheral poles. -/
theorem two_ends_off_countable_poles [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [LocallyPathConnectedSpace X] {D : Set X} (count : D.Countable) (td : IsTotallyDisconnected Dᶜ) :
    ∃ p : X, ∃ e f : EndAt p, e≠f := by
  obtain ⟨p,_,ends⟩ := two_ends_at_a_pole count td
  exact ⟨p,ends⟩

#print axioms two_ends_at_a_pole
#print axioms two_ends_off_countable_poles
end WellNestedWordProblem.Geometry.PunctureEnds
