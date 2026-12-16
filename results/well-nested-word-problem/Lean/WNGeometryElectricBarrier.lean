import WNGeometryElectricTracking
import WNGeometryElectricBallCover

/-! Ordinary geodesic vertices separate their endpoints by uniformly
bounded electric balls. The graph and both distances come from the
actual finite marking and peripheral family. -/
namespace WellNestedWordProblem.Geometry.ElectricTracking
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem contracting (m:Marking ev) (P:Presentation A) (x y:G) :
    (metric m P).d x y ≤ (wordDistance m).d x y := by
  let D := metric m P
  have walk (x:G) (w:List T) : D.d x (x*read ev w)≤w.length := by
    induction w generalizing x with
    | nil => change D.d x (x*1)≤0; rw [mul_one,D.refl]
    | cons t w ih =>
      have unit : D.d x (x*ev t)≤1 := tagged_edge_length m P (Or.inl ⟨t,rfl⟩)
      have rest := ih (x*ev t)
      have total := D.triangle x (x*ev t) ((x*ev t)*read ev w)
      change D.d x (x*(ev t*read ev w))≤w.length+1
      rw [←mul_assoc]; omega
  obtain ⟨w,eq,len⟩ := m.shortest (x⁻¹*y)
  have hit := walk x w
  rw [eq,len] at hit
  change D.d x y≤m.norm.len (x⁻¹*y)
  simpa using hit

theorem unit_arcs (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P) :
    ∃M,∀a:Arc (wordDistance m),(metric m P).d a.first a.last≤1 →
      ∀i≤a.n,(metric m P).d a.first (a.v i)≤M := by
  classical
  let D := metric m P
  let O := wordDistance m
  have qj (j:J) := (PeripheralQuasiconvex.peripheral_data m P sound big embedded j).1
  choose Q convex using qj
  let budget := (P.tags.map Q).sum
  refine ⟨budget+1,?_⟩
  intro a unit i hi
  have short (len:a.n≤1) : D.d a.first (a.v i)≤budget+1 := by
    have e := contracting m P a.first (a.v i)
    rw [a.from_first i hi] at e
    change D.d a.first (a.v i) ≤ i at e
    omega
  by_cases eq : a.first=a.last
  · apply short
    have len := a.endpoints
    rw [eq,O.refl] at len
    omega
  have positive : D.d a.first a.last≠0 := fun h=>eq ((connected m P).dist_eq_zero_iff.mp h)
  have adjacent := SimpleGraph.dist_eq_one_iff_adj.mp (show (graph m P).dist a.first a.last=1 by
    change D.d a.first a.last≤1 at unit; change D.d a.first a.last=1; omega)
  rcases adjacent.2 with ⟨t,et⟩|⟨j,p,hp,ep⟩
  · apply short
    have val : m.norm.len (ev t)≤1 := by
      have s := m.read_le [t]
      change m.norm.len (ev t * 1)≤1 at s; simpa using s
    have len := a.endpoints
    change m.norm.len (a.first⁻¹*a.last)=a.n at len
    change a.last=a.first*ev t at et
    rw [et,inv_mul_cancel_left] at len
    omega
  · change a.last=a.first*p at ep
    let b := Quasiconvex.translateArc m a.first⁻¹ a
    have b0 : b.first=1 := by change a.first⁻¹*a.first=1; group
    have b1 : b.last=p := by change a.first⁻¹*a.last=p; rw [ep]; group
    obtain ⟨s,hs,near⟩ := convex j b (b0 ▸ (peripheralSubgroup P j).one_mem) (b1 ▸ hp) i hi
    have eqOrd := MullerSchupp.CenterGeometry.dist_translate m.norm a.first (b.v i) s
    change O.d (a.first*(a.first⁻¹*a.v i)) (a.first*s)=O.d (b.v i) s at eqOrd
    have close : O.d (a.v i) (a.first*s)≤Q j := by simpa using (eqOrd ▸ near : O.d (a.first*(a.first⁻¹*a.v i)) (a.first*s)≤Q j)
    have first : D.d a.first (a.first*s)≤1 := tagged_edge_length m P (Or.inr ⟨j,s,hs,rfl⟩)
    have e := contracting m P (a.v i) (a.first*s)
    have tr := D.triangle a.first (a.first*s) (a.v i)
    rw [D.symm (a.first*s) (a.v i)] at tr
    have total : Q j≤budget := List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem (P.allTags j))
    change D.d a.first (a.v i)≤budget+1
    change D.d (a.v i) (a.first*s)≤O.d (a.v i) (a.first*s) at e
    omega

private def ofSegment {V:Type} {D:Distance V} {E:V→V→Prop} {x y:V}
    (s:Segment E D x y) : Arc D := ⟨D.d x y,s.pt,s.exactDist⟩

private theorem coerce_walk (m:Marking ev) (P:Presentation A) (keep:G→Prop) {x y:G}
    (p:WalkIn (MullerSchupp.Layers.Edge ev) keep x y) : WalkIn (graph m P).Adj keep x y := by
  induction p with
  | nil h => exact .nil h
  | @snoc u v p e keepV ih =>
    by_cases id:u=v
    · subst v; exact ih
    · exact .snoc ih ⟨id,.inl e⟩ keepV

/-- Every vertex on an ordinary geodesic has a uniformly bounded
electric ball through which every ordinary path joining the ends passes. -/
theorem ordinary_path_barrier (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) :
    ∃R,∀a:Arc (wordDistance m),∀i≤a.n,
      ¬WalkIn (MullerSchupp.Layers.Edge ev) (fun v=>R<(metric m P).d (a.v i) v) a.last a.first := by
  let D := metric m P
  let X := geodesic_graph m P
  have ge : Geodesic D := by
    intro x y; obtain ⟨s⟩ := X.segments x y
    exact ⟨ofSegment s,s.start,s.finish,rfl⟩
  obtain ⟨M,bounds⟩ := unit_arcs m P sound big embedded
  obtain ⟨R,track⟩ := tracks (OrdinaryHyperbolicity.geodesic m) ge C M hyp (contracting m P) bounds
  refine ⟨R+B,?_⟩
  intro a i hi walk
  obtain ⟨s⟩ := X.segments a.first a.last
  let b := ofSegment s
  obtain ⟨j,hj,near⟩ := track a b s.start.symm s.finish.symm i hi
  have blocked := bottleneck s.pt ((metric m P).d a.first a.last) j hj s.step s.exactDist
  rw [s.finish,s.start] at blocked
  apply blocked
  apply coerce_walk m P _
  apply walk.map id _ (fun _ _ e=>e)
  intro v far
  have tr := D.triangle (a.v i) (s.pt j) v
  change D.d (a.v i) (s.pt j)≤R at near
  change R+B<D.d (a.v i) v at far
  change B<D.d (s.pt j) v
  omega

#print axioms ordinary_path_barrier
end WellNestedWordProblem.Geometry.ElectricTracking
