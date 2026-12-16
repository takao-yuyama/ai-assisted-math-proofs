import WellNestedWordProblem.CubicalGeometry.BoundedStepTracking
import WellNestedWordProblem.CubicalGeometry.PeripheralEdgeNear

/-! Phase vertices of electric geodesics joining a quasiconvex
subset remain uniformly close to the subset in the original word
metric. Long peripheral steps mark both endpoints. The intervening
portions have bounded ordinary steps and are uniformly tracked. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

private theorem bracket (n p : Nat) (valid : p≤n) (marked : Nat→Prop) (start : marked 0) (finish : marked n)
    (miss : ¬marked p) : ∃s t,s<p ∧ p<t ∧ t≤n ∧ marked s ∧ marked t ∧ ∀j,s<j → j<t → ¬marked j := by
  classical
  let left := (Finset.range (p+1)).filter marked
  let right := (Finset.range (n+1)).filter (fun i => p ≤ i ∧ marked i)
  obtain ⟨s,hs,maximal⟩ := left.exists_max_image id ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),start⟩⟩
  obtain ⟨t,ht,minimal⟩ := right.exists_min_image id ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),valid,finish⟩⟩
  obtain ⟨inside,ms⟩ := Finset.mem_filter.mp hs
  obtain ⟨inside',pt,mt⟩ := Finset.mem_filter.mp ht
  have sp : s≤p := Nat.le_of_lt_succ (Finset.mem_range.mp inside)
  have tn : t≤n := Nat.le_of_lt_succ (Finset.mem_range.mp inside')
  refine ⟨s,t,lt_of_le_of_ne sp (fun e => miss (e ▸ ms)),lt_of_le_of_ne pt (fun e => miss (e ▸ mt)),tn,ms,mt,?_⟩
  intro j sj jt mj
  by_cases left_ : j≤p
  · exact (Nat.not_lt_of_ge (maximal j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),mj⟩))) sj
  · exact (Nat.not_lt_of_ge (minimal j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,mj⟩))) jt

theorem phase_vertices_near [Fintype I] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃K : Nat,∀U : Set G,SetConvex (wordDistance m) U S → ∀a : TaggedArc m P,
      a.path.first∈U → a.path.last∈U → ∀p≤a.path.n,∃u∈U,(wordDistance m).d (a.path.v p) u≤K := by
  classical
  let O := wordDistance m
  obtain ⟨B,R,large⟩ := peripheral_edge_near C Q S hyp qc am
  let L := max B 1
  obtain ⟨M,tracks⟩ := WellNestedWordProblem.CubicalGeometry.BoundedSteps.tracks C L hyp (contracting m P)
  refine ⟨max R (M+(3*R+C)+S),?_⟩
  intro U convex a start finish p valid
  let marked (k : Nat) := ∃u∈U,O.d (a.path.v k) u≤R
  by_cases hit : marked p
  · obtain ⟨u,hu,close⟩ := hit
    exact ⟨u,hu,close.trans (Nat.le_max_left ..)⟩
  obtain ⟨s,t,sp,pt,tn,ms,mt,empty⟩ := bracket a.path.n p valid marked
    ⟨_,start,(O.refl _).le.trans (Nat.zero_le _)⟩ ⟨_,finish,(O.refl _).le.trans (Nat.zero_le _)⟩ hit
  have cap (k) (sk : s≤k) (kt : k<t) : O.d (a.path.v k) (a.path.v (k+1))≤L := by
    by_contra! long
    have step := a.step k (by omega)
    cases e : a.tag k with
    | none => rw [e] at step; exact (Nat.not_lt_of_ge (step.trans (Nat.le_max_right ..))) long
    | some tag =>
      obtain ⟨l,r⟩ := large U convex a start finish tag k (by omega) e ((Nat.le_max_left ..).trans_lt long)
      by_cases eq : s=k
      · exact empty (k+1) (by omega) (by omega) r
      · exact empty k (by omega) kt l
  let arc := (a.front t tn).back s (by change s≤t; omega)
  have first : arc.path.first=a.path.v s := by simp [arc,TaggedArc.front,Arc.pre]
  have last : arc.path.last=a.path.v t := by simp [arc]
  have val (k : Nat) : arc.path.v k=a.path.v (s+k) := rfl
  obtain ⟨b,b0,b1,_⟩ := OrdinaryHyperbolicity.geodesic m arc.path.first arc.path.last
  obtain ⟨i,hi,near⟩ := tracks arc.path (by
    intro k hk
    change k<t-s at hk
    exact cap (s+k) (by omega) (by omega)) b b0.symm b1.symm (p-s) (by change p-s≤t-s; omega)
  obtain ⟨u,hu,du⟩ := ms
  obtain ⟨v,hv,dv⟩ := mt
  obtain ⟨c,c0,c1,_⟩ := OrdinaryHyperbolicity.geodesic m u v
  obtain ⟨j,hj,join_⟩ := close_arcs C hyp b c R (by rwa [b0,first,c0]) (by rwa [b1,last,c1]) i hi
  obtain ⟨w,hw,dist⟩ := convex c (c0 ▸ hu) (c1 ▸ hv) j hj
  rw [val,Nat.add_sub_of_le sp.le] at near
  exact ⟨w,hw,((O.triangle _ _ _).trans (Nat.add_le_add ((O.triangle _ _ _).trans (Nat.add_le_add near join_)) dist)).trans (Nat.le_max_right ..)⟩

#print axioms phase_vertices_near
end WellNestedWordProblem.CubicalGeometry.Depth
