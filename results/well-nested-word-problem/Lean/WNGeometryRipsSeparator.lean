import WNGeometryElectricBarrier
import WNGeometryHyperbolicWall
import WNGeometryWallOrbits

/-! Uniform ordinary neighbourhoods of quasiconvex virtually free
subgroups separate ordinary geodesics, even for paths in the Rips graph.
The complementary sides have finitely generated stabilizers. -/
namespace WellNestedWordProblem.Geometry.ElectricTracking
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.Walls
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem predicate_fg (H:Subgroup G) (gen:H.FG) : MullerSchupp.PathGrowth.FinitelyGenerated (·∈H) := by
  classical
  obtain ⟨s,eq⟩ := gen
  refine ⟨s.toList,?_⟩
  intro x
  rw [←eq]
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact .gen (by simpa using hx)
    | one => exact .unit
    | mul x y _ _ hx hy => exact .mult hx hy
    | inv x _ hx => exact .inv hx
  · intro hx
    induction hx with
    | unit => exact Subgroup.one_mem _
    | gen h => exact Subgroup.subset_closure (by simpa using h)
    | mult _ _ h j => exact Subgroup.mul_mem _ h j
    | inv _ h => exact Subgroup.inv_mem _ h

private theorem spell_inside (m:Marking ev) (S:G→Prop) (x:G) (w:List T)
    (safe:∀v,(wordDistance m).d x v≤w.length → S v) :
    WalkIn (MullerSchupp.Layers.Edge ev) S x (x*read ev w) := by
  let O := wordDistance m
  induction w generalizing x with
  | nil => simpa only [show read ev []=(1:G) from rfl,mul_one] using
      (WalkIn.nil (safe x (by rw [O.refl]; omega)) : WalkIn (MullerSchupp.Layers.Edge ev) S x x)
  | cons t w ih =>
    have len : m.norm.len (ev t)≤1 := by have a := m.read_le [t]; change m.norm.len (ev t*1)≤1 at a; simpa using a
    have first : O.d x (x*ev t)≤1 := by change m.norm.len (x⁻¹*(x*ev t))≤1; simpa using len
    have atWall : S x := safe x (by rw [O.refl]; omega)
    have next : S (x*ev t) := safe _ (first.trans (by simp))
    have tail := ih (x*ev t) (by
      intro v e
      apply safe
      have tr := O.triangle x (x*ev t) v
      change O.d (x*ev t) v≤w.length at e
      change O.d x v≤w.length+1
      omega)
    have beginPath : WalkIn (MullerSchupp.Layers.Edge ev) S x (x*ev t) := .snoc (.nil atWall) ⟨t,rfl⟩ next
    simpa only [show read ev (t::w)=ev t*read ev w from rfl,mul_assoc] using beginPath.trans tail

private theorem expand_rips (m:Marking ev) (H:Subgroup G) (R W:Nat) {x y:G}
    (walk:WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G)) (fun p=>¬Neighborhood m (·∈H) (W+R) p) x y) :
    WalkIn (MullerSchupp.Layers.Edge ev) (fun p=>¬Neighborhood m (·∈H) W p) x y := by
  let O := wordDistance m
  have weaker (p) (notIn:¬Neighborhood m (·∈H) (W+R) p) : ¬Neighborhood m (·∈H) W p := by
    rintro ⟨h,hh,near⟩; exact notIn ⟨h,hh,by omega⟩
  induction walk with
  | nil h => exact .nil (weaker _ h)
  | @snoc b c prev edge high ih =>
    obtain ⟨s,sc⟩ := edge
    change c=b*s.val at sc
    obtain ⟨w,ew,lw⟩ := m.shortest s.val
    have len : w.length≤R := lw ▸ s.property
    have path := spell_inside m (fun x=>¬Neighborhood m (·∈H) W x) b w (by
      intro v dv
      rintro ⟨h,hh,near⟩
      apply prev.last
      refine ⟨h,hh,?_⟩
      have tr := O.triangle h v b
      rw [O.symm v b] at tr
      change O.d h v≤W at near
      change O.d b v≤w.length at dv
      change O.d h b≤W+R
      omega)
    rw [ew,←sc] at path
    exact ih.trans path

/-- One width and one subgroup suffice for all ordinary geodesics through
the identity. The complementary Rips components have finitely generated
stabilizers in that same virtually free subgroup. -/
theorem basepoint_separator (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) :
    ∃H:Subgroup G,(∃Q,IsQuasiconvex m H Q) ∧ FreeSub H ∧ ∃w:Nat,
      (∀a:Arc (wordDistance m),∀i≤a.n,a.v i=1 →
        ¬WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m (2*C+1)→G))
          (fun x=>¬Neighborhood m (·∈H) w x) a.last a.first) ∧
      ∀o,¬Neighborhood m (·∈H) w o →
        MullerSchupp.PathGrowth.FinitelyGenerated (SideStabilizer (·∈H)
          (Outer (Subtype.val:RipsLetter m (2*C+1)→G) (Neighborhood m (·∈H) w) o)) := by
  classical
  obtain ⟨L,barrier⟩ := ordinary_path_barrier m P sound big embedded C hyp B bottleneck
  obtain ⟨H,⟨Q,qc⟩,free,rs,cover⟩ := electric_ball_cover m P sound big embedded C hyp L
  let D := metric m P
  let O := wordDistance m
  let W := (rs.map m.norm.len).sum
  let R := 2*C+1
  have ball (x:G) (hx:D.d 1 x≤L) : Neighborhood m (·∈H) W x := by
    obtain ⟨r,hr,hrH⟩ := cover x hx
    have norm : m.norm.len r≤W := List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem hr)
    refine ⟨x*r⁻¹,hrH,?_⟩
    change m.norm.len ((x*r⁻¹)⁻¹*x)≤W
    simpa [mul_assoc] using norm
  have sg : MullerSchupp.PathGrowth.SubgroupPredicate (·∈H) := ⟨H.one_mem,fun h k=>H.mul_mem h k,fun h=>H.inv_mem h⟩
  obtain ⟨w,width,stabs⟩ := outside_neighborhood_stabilizer m C R (by rfl) hyp (·∈H) sg
    (predicate_fg H (finite_generators m H Q qc)) (W+R)
  refine ⟨H,⟨Q,qc⟩,free,w,?_,stabs⟩
  intro a i hi ai walk
  have expanded := expand_rips m H R W (walk.map id (fun x out h=>by
    obtain ⟨v,hv,dist⟩ := h; exact out ⟨v,hv,dist.trans width⟩) (fun _ _ e=>e))
  apply barrier a i hi
  apply expanded.map id _ (fun _ _ e=>e)
  intro x out
  change L<(metric m P).d (a.v i) x
  rw [ai]
  exact Nat.lt_of_not_ge (fun low=>out (ball x low))

#print axioms basepoint_separator
end WellNestedWordProblem.Geometry.ElectricTracking
