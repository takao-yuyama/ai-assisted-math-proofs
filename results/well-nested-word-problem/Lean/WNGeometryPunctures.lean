import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Perfect

/-! Removing countably many points cannot disconnect a locally connected
complete metric continuum without local cut points. For the boundary
argument in §9 connectedness suffices; this proof makes no use of paths. -/
namespace WellNestedWordProblem.Geometry.Punctures
open Set Topology
variable {X : Type} [MetricSpace X] [CompleteSpace X]

private theorem dense_complement [ConnectedSpace X] [Nontrivial X]
    {D : Set X} (count : D.Countable) : Dense Dᶜ := by
  classical
  let _ : Countable D := count.to_subtype
  have news (x : D) : Dense ({(x:X)}ᶜ : Set X) := by
    apply dense_compl_singleton_iff_not_open.mpr
    intro openOne
    obtain ⟨z,mem,ne⟩ := preperfect_iff_nhds.mp (PerfectSpace.univ_preperfect (α:=X))
      (x:X) (mem_univ _) _ (openOne.mem_nhds (mem_singleton _))
    exact ne mem.1
  have d := dense_iInter_of_isOpen (fun x : D => isClosed_singleton.isOpen_compl (s := {(x:X)})) news
  have eq : (⋂ x : D, ({(x:X)}ᶜ : Set X)) = Dᶜ := by
    ext z; simp; aesop
  rwa [eq] at d

/-- A nonempty, closed, countable subspace of a complete metric space
contains a relatively isolated point. -/
private theorem isolated {F : Set X} (closed : IsClosed F) (count : F.Countable) (ne : F.Nonempty) :
    ∃ p∈F, ∃ W : Set X, IsOpen W ∧ p∈W ∧ ∀ q∈W, q∈F → q=p := by
  classical
  let _ : CompleteSpace F := closed.completeSpace_coe
  let _ : Countable F := count.to_subtype
  let _ : Nonempty F := ne.to_subtype
  have cover : (⋃ p : F, ({p} : Set F))=univ := by ext z; simp
  obtain ⟨p,z,hz⟩ := nonempty_interior_of_iUnion_of_closed (fun p : F => isClosed_singleton (x:=p)) cover
  have ez := Set.mem_singleton_iff.mp (interior_subset hz : z ∈ ({p} : Set F))
  subst z
  have eq : interior ({p} : Set F) = {p} :=
    Subset.antisymm interior_subset (by simpa using hz)
  have openOne : IsOpen ({p} : Set F) := eq ▸ isOpen_interior
  obtain ⟨W,openW,pre⟩ := isOpen_induced_iff.mp openOne
  have mem (u : F) : u.val∈W ↔ u=p := by
    change u∈Subtype.val ⁻¹' W ↔ _
    rw [pre]; rfl
  exact ⟨p,p.property,W,openW,(mem _).mpr rfl,fun q hq qF =>
    congrArg Subtype.val ((mem ⟨q,qF⟩).mp hq)⟩

/-- Two open sets separating the complement of a countable subset have
an isolated common frontier point. No local connectivity is needed. -/
theorem isolated_frontier [ConnectedSpace X] [Nontrivial X] {D : Set X} (count:D.Countable)
    {U V:Set X} (ou:IsOpen U) (ov:IsOpen V) (cover:Dᶜ⊆U∪V)
    (left:(Dᶜ∩U).Nonempty) (right:(Dᶜ∩V).Nonempty) (none:¬(Dᶜ∩(U∩V)).Nonempty) :
    Disjoint U V ∧ closure U ∪ closure V=univ ∧ ∃p∈D,p∈closure U ∩ closure V ∧
      ∃W:Set X, IsOpen W ∧ p∈W ∧ ∀q∈W,q∈closure U ∩ closure V → q=p := by
  classical
  have dense := dense_complement count
  have dis : Disjoint U V := by
    apply Set.disjoint_iff_inter_eq_empty.mpr
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y,hy⟩ := dense.inter_open_nonempty _ (ou.inter ov) ⟨x,hx⟩
    apply none
    exact ⟨y,hy.2,hy.1⟩
  have disU : Disjoint U (closure V) := dis.closure_right ou
  have disV : Disjoint V (closure U) := dis.symm.closure_right ov
  have union : closure U ∪ closure V = univ := by
    apply Set.eq_univ_of_univ_subset
    rw [←dense.closure_eq,←closure_union]
    exact closure_mono cover
  let F := closure U ∩ closure V
  have Fclosed : IsClosed F := isClosed_closure.inter isClosed_closure
  have Fsub : F⊆D := by
    intro x hx
    by_contra xD
    rcases cover xD with u | v
    · exact Set.disjoint_left.mp disU u hx.2
    · exact Set.disjoint_left.mp disV v hx.1
  have nonemptyF : F.Nonempty := by
    by_contra empty
    have cover' : univ⊆ (closure V)ᶜ ∪ (closure U)ᶜ := by
      intro x _
      by_contra neither
      exact empty ⟨x,by simpa [F,not_or,and_comm] using neither⟩
    obtain ⟨l,hl⟩ := left
    obtain ⟨r,hr⟩ := right
    obtain ⟨w,_,notV,notU⟩ := isPreconnected_univ _ _ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl cover'
      ⟨l,mem_univ _,fun h => Set.disjoint_left.mp disU hl.2 h⟩
      ⟨r,mem_univ _,fun h => Set.disjoint_left.mp disV hr.2 h⟩
    have h : w∈closure U ∪ closure V := union ▸ mem_univ _
    exact h.elim notU notV
  obtain ⟨p,pF,W,wo,pW,only⟩ := isolated Fclosed (count.mono Fsub) nonemptyF
  exact ⟨dis,union,p,Fsub pF,pF,W,wo,pW,only⟩

/-- At one point of the prescribed countable set, two disjoint open
sets cover the punctured neighbourhood and accumulate on its puncture. -/
theorem isolated_puncture [ConnectedSpace X] [Nontrivial X] {D:Set X} (count:D.Countable)
    (td:IsTotallyDisconnected Dᶜ) :
    ∃p∈D,∃W U V:Set X, IsOpen W ∧ p∈W ∧ IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      W \ {p}⊆U∪V ∧ p∈closure U ∧ p∈closure V := by
  classical
  have disc : ¬IsPreconnected Dᶜ := by
    intro connected
    have few := (td Dᶜ Subset.rfl connected).closure
    rw [(dense_complement count).closure_eq] at few
    obtain ⟨x,y,ne⟩ := exists_pair_ne X
    exact ne (few (mem_univ x) (mem_univ y))
  unfold IsPreconnected at disc
  push Not at disc
  obtain ⟨U,V,ou,ov,cover,left,right,none⟩ := disc
  obtain ⟨dis,union,p,pD,pF,W,wo,pW,only⟩ := isolated_frontier count ou ov cover left right (fun nonempty=>nonempty.ne_empty none)
  refine ⟨p,pD,W,(closure V)ᶜ,(closure U)ᶜ,wo,pW,isClosed_closure.isOpen_compl,
    isClosed_closure.isOpen_compl,?_,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr; intro z h₁ h₂
    have e:z∈closure U ∪ closure V := union ▸ mem_univ _
    exact e.elim h₂ h₁
  · intro z hz
    by_contra neither
    have mem : z∈closure U ∩ closure V := by simpa [not_or,and_comm] using neither
    exact hz.2 (only z hz.1 mem)
  · exact closure_mono (Set.disjoint_left.mp (dis.closure_right ou)) pF.1
  · exact closure_mono (Set.disjoint_left.mp (dis.symm.closure_right ov)) pF.2

/-- The local condition is about removal of one point from a connected
open neighbourhood of that very point. -/
def NoLocalCutPoint (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → IsConnected U → ∀ p∈U, IsPreconnected (U \ {p})

/-- An open separation of the punctured continuum would yield a nonempty
countable closed common frontier. Its isolated point separates a connected
open neighbourhood, contradicting the local hypothesis. -/
theorem connected_complement_of_no_cut_on [ConnectedSpace X] [Nontrivial X] [LocallyConnectedSpace X]
    {D : Set X} (count : D.Countable)
    (nocut : ∀ p∈D, ∀ U : Set X, IsOpen U → IsConnected U → p∈U → IsPreconnected (U \ {p})) :
    IsConnected Dᶜ := by
  classical
  have dense := dense_complement count
  refine ⟨dense.nonempty,?_⟩
  intro U V ou ov cover left right
  by_contra none
  obtain ⟨dis,union,p,pD,pF,W,wo,pW,only⟩ := isolated_frontier count ou ov cover left right none
  have disU : Disjoint U (closure V) := dis.closure_right ou
  have disV : Disjoint V (closure U) := dis.symm.closure_right ov
  let F := closure U ∩ closure V
  obtain ⟨C,⟨co,pC,cc⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp (wo.mem_nhds pW)
  have coverC : C \ {p} ⊆ (closure V)ᶜ ∪ (closure U)ᶜ := by
    intro z hz
    by_contra neither
    have zF : z∈F := by simpa [F,not_or,and_comm] using neither
    exact hz.2 (only z (sub hz.1) zF)
  obtain ⟨l,lc,lu⟩ := (mem_closure_iff.mp pF.1) C co pC
  obtain ⟨r,rc,rv⟩ := (mem_closure_iff.mp pF.2) C co pC
  have lp : l≠p := by rintro rfl; exact Set.disjoint_left.mp disU lu pF.2
  have rp : r≠p := by rintro rfl; exact Set.disjoint_left.mp disV rv pF.1
  obtain ⟨z,_,notV,notU⟩ := nocut p pD C co cc pC _ _ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl coverC
    ⟨l,⟨lc,lp⟩,fun h => Set.disjoint_left.mp disU lu h⟩
    ⟨r,⟨rc,rp⟩,fun h => Set.disjoint_left.mp disV rv h⟩
  have h : z∈closure U ∪ closure V := union ▸ mem_univ _
  exact h.elim notU notV

theorem connected_complement [ConnectedSpace X] [Nontrivial X] [LocallyConnectedSpace X]
    (nocut : NoLocalCutPoint X) {D : Set X} (count : D.Countable) : IsConnected Dᶜ :=
  connected_complement_of_no_cut_on count (fun p _ U ou cc hp => nocut U ou cc p hp)

/-- The separating point may be chosen in the prescribed countable set. -/
theorem local_cut_in_countable_poles [ConnectedSpace X] [Nontrivial X] [LocallyConnectedSpace X]
    {D : Set X} (count : D.Countable) (td : IsTotallyDisconnected Dᶜ) :
    ∃ p∈D, ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ p∈U ∧ ¬IsPreconnected (U \ {p}) := by
  classical
  by_contra missing
  have nocut : ∀ p∈D, ∀ U : Set X, IsOpen U → IsConnected U → p∈U → IsPreconnected (U \ {p}) := by
    intro p pd U ou cc hp
    by_contra cut
    exact missing ⟨p,pd,U,ou,cc,hp,cut⟩
  have small := (td Dᶜ (Subset.rfl) (connected_complement_of_no_cut_on count nocut).isPreconnected).closure
  rw [(dense_complement count).closure_eq] at small
  obtain ⟨a,b,ne⟩ := exists_pair_ne X
  exact ne (small (mem_univ a) (mem_univ b))

/-- The form used for the boundary of a one-ended nonelementary
quasiconvex subgroup: total disconnectedness off the countable family of
peripheral poles forces an actual local cut in a connected open set. -/
theorem local_cut_of_totally_disconnected_complement [ConnectedSpace X] [Nontrivial X]
    [LocallyConnectedSpace X] {D : Set X} (count : D.Countable) (td : IsTotallyDisconnected Dᶜ) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ ∃ p∈U, ¬IsPreconnected (U \ {p}) := by
  obtain ⟨p,_,U,ou,c,hp,cut⟩ := local_cut_in_countable_poles count td
  exact ⟨U,ou,c,p,hp,cut⟩

#print axioms connected_complement
#print axioms local_cut_of_totally_disconnected_complement
end WellNestedWordProblem.Geometry.Punctures
