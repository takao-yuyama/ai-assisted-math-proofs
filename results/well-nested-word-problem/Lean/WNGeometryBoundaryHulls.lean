import WNGeometryRationalFrontier

/-! A compact subset of a connected open part of a locally connected
compact Hausdorff space lies in a compact connected subset of that same
open part. The compact set can be chosen as a neighbourhood. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology Filter
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]

private theorem compact_piece {Y:Set X} (op:IsOpen Y) {z:X} (inside:z∈Y) :
    ∃K:Set X, IsCompact K ∧ IsConnected K ∧ z∈interior K ∧ K⊆Y := by
  obtain ⟨A,neigh,closed,sub⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds inside)
  obtain ⟨V,Vsub,openV,zV,conn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstanceAs (LocallyConnectedSpace X)) z A neigh
  exact ⟨closure V,isClosed_closure.isCompact,conn.closure,interior_mono subset_closure (show z∈interior V by rwa [openV.interior_eq]),
    (closure_minimal Vsub closed).trans sub⟩

private theorem linked {Y:Set X} (op:IsOpen Y) (connected:IsConnected Y) (x:X) (hx:x∈Y) (y:X) (hy:y∈Y) :
    ∃K:Set X,IsCompact K ∧ IsConnected K ∧ x∈K ∧ y∈K ∧ K⊆Y := by
  let Z := {v:X | ∃K:Set X,IsCompact K ∧ IsConnected K ∧ x∈K ∧ v∈K ∧ K⊆Y}
  have start : x∈Z := ⟨{x},isCompact_singleton,isConnected_singleton,rfl,rfl,singleton_subset_iff.mpr hx⟩
  have insert {u v:X} (h:u∈Z) {F:Set X} (compact:IsCompact F) (conn:IsConnected F) (uF:u∈F) (vF:v∈F) (sub:F⊆Y) :
      v∈Z := by
    obtain ⟨K,c,kc,xk,uk,within⟩ := h
    exact ⟨K∪F,c.union compact,kc.union ⟨u,uk,uF⟩ conn,Or.inl xk,Or.inr vF,union_subset within sub⟩
  have openZ : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr; intro u hu
    obtain ⟨K,_,_,_,uk,inside⟩ := (show u∈Z from hu)
    obtain ⟨F,fc,connectedF,mem,within⟩ := compact_piece op (inside uk)
    exact mem_of_superset (isOpen_interior.mem_nhds mem) (fun v hv=>insert hu fc connectedF (interior_subset mem) (interior_subset hv) within)
  have openOutside : IsOpen (Y \ Z) := by
    apply isOpen_iff_mem_nhds.mpr; intro u hu
    obtain ⟨F,fc,connectedF,mem,within⟩ := compact_piece op hu.1
    refine mem_of_superset (isOpen_interior.mem_nhds mem) (fun v hv=>⟨within (interior_subset hv),?_⟩)
    intro inZ; exact hu.2 (insert inZ fc connectedF (interior_subset hv) (interior_subset mem) within)
  have all:Y⊆Z := connected.isPreconnected.subset_left_of_subset_union openZ openOutside
    (Set.disjoint_left.mpr (fun _ h k=>k.2 h)) (fun z hz=>by by_cases member:z∈Z; exact Or.inl member; exact Or.inr ⟨hz,member⟩) ⟨x,hx,start⟩
  exact all hy

theorem compact_connected_hull {Y:Set X} (openY:IsOpen Y) (connected:IsConnected Y) {A:Set X}
    (compact:IsCompact A) (within:A⊆Y) :
    ∃K:Set X,IsCompact K ∧ IsConnected K ∧ A⊆interior K ∧ K⊆Y := by
  classical
  obtain ⟨x,hx⟩ := connected.nonempty
  have around (a:A) : ∃K:Set X,IsCompact K ∧ IsConnected K ∧ x∈K ∧ a.val∈interior K ∧ K⊆Y := by
    obtain ⟨F,fc,connF,member,fsub⟩ := compact_piece openY (within a.property)
    obtain ⟨H,hc,connH,xH,aH,hsub⟩ := linked openY connected x hx a.val (within a.property)
    exact ⟨H∪F,hc.union fc,connH.union ⟨a,aH,interior_subset member⟩ connF,Or.inl xH,
      interior_mono subset_union_right member,union_subset hsub fsub⟩
  choose K kc conn anchor neighbourhood sub using around
  have cover : A ⊆ ⋃a:A,interior (K a) := fun a ha=>mem_iUnion.mpr ⟨⟨a,ha⟩,neighbourhood _⟩
  obtain ⟨s,included⟩ := compact.elim_finite_subcover (fun a:A=>interior (K a)) (fun _=>isOpen_interior) cover
  let F := ⋃a∈s,K a
  have compactF : IsCompact F := s.isCompact_biUnion (fun i _=>kc i)
  have connF : IsPreconnected F := by
    change IsPreconnected (⋃a∈s,K a)
    rw [show (⋃a∈s,K a)=(⋃a:s,K a.val) by ext z; simp]
    exact isPreconnected_iUnion (s:=fun i:s=>K i.val) ⟨x,mem_iInter.mpr (fun i=>anchor i.val)⟩ (fun i=>(conn i.val).isPreconnected)
  have inside : A⊆interior F := fun a h=>by
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (included h)
    exact interior_mono (subset_iUnion₂_of_subset i hi Subset.rfl) mem
  have Fsub : F⊆Y := iUnion₂_subset (fun i _=>sub i)
  rcases A.eq_empty_or_nonempty with e|⟨a,inc⟩
  · exact ⟨{x},isCompact_singleton,isConnected_singleton,by simp [e],singleton_subset_iff.mpr hx⟩
  · exact ⟨F,compactF,⟨⟨a,interior_subset (inside inc)⟩,connF⟩,inside,Fsub⟩

#print axioms compact_connected_hull
end WellNestedWordProblem.Geometry.RayBoundary
