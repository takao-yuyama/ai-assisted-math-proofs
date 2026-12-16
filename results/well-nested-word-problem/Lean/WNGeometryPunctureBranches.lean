import WNGeometryPunctureEnds

/-! Nested connected neighbourhoods select Freudenthal ends at a local
cut point using only local connectedness. This construction does not
require a parametrized path approaching the chosen puncture. -/
namespace WellNestedWordProblem.Geometry.PunctureEnds
open Set Topology Filter
variable {X:Type} [MetricSpace X]

private structure Branch (p:X) where
  U : Set X
  openU : IsOpen U
  connectedU : IsConnected U
  base : p∈U
  z : X
  member : z∈U \ {p}

private def Branch.part {p:X} (b:Branch p) := connectedComponentIn (b.U \ {p}) b.z

private theorem Branch.within {p:X} (b:Branch p) : b.part ⊆ b.U \ {p} := connectedComponentIn_subset ..

private theorem Branch.occurs {p:X} (b:Branch p) : b.z∈b.part := mem_connectedComponentIn b.member

variable [LocallyConnectedSpace X]

private theorem Branch.approaches {p:X} (b:Branch p) : p∈closure b.part := by
  classical
  by_contra missing
  let W := closure b.part ∩ (b.U \ {p})
  have sub : b.part ⊆ W := fun x h=>⟨subset_closure h,b.within h⟩
  have conn : IsPreconnected W := (isPreconnected_connectedComponentIn (F:=b.U \ {p}) (x:=b.z)).subset_closure sub inter_subset_left
  have closedIn : closure b.part ∩ b.U ⊆ b.part := by
    intro x hx
    have ne : x≠p := by rintro rfl; exact missing hx.1
    exact (conn.subset_connectedComponentIn (sub b.occurs) inter_subset_right) ⟨hx.1,hx.2,ne⟩
  have all := b.connectedU.isPreconnected.subset_of_closure_inter_subset ((b.openU.sdiff isClosed_singleton).connectedComponentIn)
    ⟨b.z,b.member.1,b.occurs⟩ closedIn
  exact (b.within (all b.base)).2 rfl

private theorem Branch.refine {p:X} (b:Branch p) (n:Nat) :
    ∃a:Branch p,a.part⊆b.part ∧ a.U⊆Metric.ball p (1/(n+1:ℝ)) := by
  have nhood : b.U ∩ Metric.ball p (1/(n+1:ℝ)) ∈ 𝓝 p := inter_mem (b.openU.mem_nhds b.base)
    (Metric.ball_mem_nhds p (by positivity))
  obtain ⟨V,sub,opV,pV,conn⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X›) p _ nhood
  obtain ⟨z,zV,zB⟩ := (mem_closure_iff_nhds.mp b.approaches) V (opV.mem_nhds pV)
  let a : Branch p := ⟨V,opV,conn,pV,z,zV,(b.within zB).2⟩
  refine ⟨a,?_,fun x h=>(sub h).2⟩
  have within : V \ {p} ⊆ b.U \ {p} := fun x hx=>⟨(sub hx.1).1,hx.2⟩
  change connectedComponentIn (V \ {p}) z ⊆ b.part
  rw [show b.part=connectedComponentIn (b.U \ {p}) z from connectedComponentIn_eq zB]
  exact connectedComponentIn_mono z within

private noncomputable def branches {p:X} (b:Branch p) : Nat→Branch p
  | 0 => b
  | n+1 => ((branches b n).refine n).choose

private theorem shrinking {p:X} (b:Branch p) : Antitone (fun n=>(branches b n).part) :=
  antitone_nat_of_succ_le (fun n=>((branches b n).refine n).choose_spec.1)

private theorem avoids {p:X} (b:Branch p) (K:Obstacle p) : ∃n,(branches b n).part⊆outside K := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (K.property.1.isClosed.isOpen_compl.mem_nhds K.property.2)
  obtain ⟨n,lt⟩ := exists_nat_one_div_lt pos
  refine ⟨n+1,?_⟩; intro z hz
  have atN := (branches b (n+1)).within hz
  have ball := ((branches b n).refine n).choose_spec.2 atN.1
  exact ⟨sub (Metric.ball_subset_ball lt.le ball),atN.2⟩

private noncomputable def sideAt {p:X} (b:Branch p) (K:Obstacle p) : Set X :=
  connectedComponentIn (outside K) (branches b (avoids b K).choose).z

private theorem enters {p:X} (b:Branch p) (K:Obstacle p) {n:Nat} (large:(avoids b K).choose≤n) :
    (branches b n).z∈sideAt b K := by
  let j := (avoids b K).choose
  have sub : (branches b j).part⊆sideAt b K :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (branches b j).occurs (avoids b K).choose_spec
  exact sub (shrinking b large (branches b n).occurs)

private noncomputable def viaBranches {p:X} (b:Branch p) : EndAt p where
  side := sideAt b
  component K := ⟨_,(avoids b K).choose_spec (branches b _).occurs,rfl⟩
  nested K L sub := by
    let n := max (avoids b K).choose (avoids b L).choose
    let z := (branches b n).z
    have k : z∈sideAt b K := enters b K (Nat.le_max_left ..)
    have l : z∈sideAt b L := enters b L (Nat.le_max_right ..)
    rw [show sideAt b L=connectedComponentIn (outside L) z from connectedComponentIn_eq l,
      show sideAt b K=connectedComponentIn (outside K) z from connectedComponentIn_eq k]
    exact connectedComponentIn_mono _ (fun x h=>⟨fun e=>h.1 (sub e),h.2⟩)

private theorem remembered {p:X} (b:Branch p) (K:Obstacle p) (eq:outside K=b.U \ {p}) :
    (viaBranches b).side K=b.part := by
  let n := (avoids b K).choose
  have kept : (branches b n).z∈b.part := shrinking b (Nat.zero_le n) (branches b n).occurs
  change connectedComponentIn (outside K) (branches b n).z=b.part
  rw [eq]; exact (connectedComponentIn_eq kept).symm

theorem ends_at_local_cut_lc [CompactSpace X] {U:Set X} (openU:IsOpen U) (conn:IsConnected U)
    (p:X) (hp:p∈U) (cut:¬IsPreconnected (U \ {p})) : ∃ e f:EndAt p,e≠f := by
  classical
  let D := U \ {p}
  change ¬IsPreconnected D at cut
  obtain ⟨x,hx⟩ : D.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun e=>cut (e ▸ isPreconnected_empty))
  obtain ⟨y,hy,other⟩ : ∃y∈D,y∉connectedComponentIn D x := by
    by_contra! same
    apply cut; rw [←Subset.antisymm (connectedComponentIn_subset D x) same]
    exact isPreconnected_connectedComponentIn
  let a : Branch p := ⟨U,openU,conn,hp,x,hx⟩
  let b : Branch p := ⟨U,openU,conn,hp,y,hy⟩
  let K : Obstacle p := ⟨Uᶜ,openU.isClosed_compl.isCompact,fun e=>e hp⟩
  have eq : outside K=D := by simp [outside,K,D]
  refine ⟨viaBranches a,viaBranches b,?_⟩
  intro same
  have e := congrArg (fun E:EndAt p=>E.side K) same
  change (viaBranches a).side K=(viaBranches b).side K at e
  rw [remembered a K eq,remembered b K eq] at e
  apply other
  change b.z∈a.part
  rw [e]; exact b.occurs

#print axioms ends_at_local_cut_lc
end WellNestedWordProblem.Geometry.PunctureEnds
