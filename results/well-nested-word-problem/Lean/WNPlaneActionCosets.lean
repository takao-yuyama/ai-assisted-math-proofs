import WNPlaneTorsionSplice
import WNPlaneMapSelection

/-! Every coset of a homomorphism with periodic image has an
infinite-order representative in the ambient group. The representative
can simultaneously avoid finitely many prescribed directions. -/
namespace WNPlane.FreeLift
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG MapDirections
attribute [local instance] WNPlane.projectInstance
variable {F G P T:Type} [Group F] [Group G] [Group P] [Group.FG F]

theorem kernel_axis (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) (act:F→*P) (periodic:∀x:F,IsOfFinOrder (act x))
    (zs:List G) (live:∀z∈zs,InfiniteOrder z) :
    ∃v:F,act v=1 ∧ InfiniteOrder (f v) ∧ ∀z∈zs,¬Related (f v) z := by
  classical
  let chars : Empty→F→*Multiplicative ℚ := Empty.elim
  obtain ⟨x,infx,_,other,_⟩ := all_directions tf m wp (fun _:Unit => f) (fun _ => large) zs live chars ∅ (by simp)
  obtain ⟨n,pos,one⟩ := (periodic x).exists_pow_eq_one
  have alive : InfiniteOrder (f x^n) := (infinite_iff _).mpr (by
    simpa [isOfFinOrder_pow,pos.ne'] using (infinite_iff _).mp (infx ()))
  refine ⟨x^n,by rw [map_pow,one],by simpa using alive,?_⟩
  intro z hz r
  rw [map_pow] at r
  exact other () z hz (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (raw_power_relation _ pos)) r)

theorem live_representative (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) (act:F→*P) (periodic:∀x:F,IsOfFinOrder (act x)) (h:F) :
    ∃v:F,act v=act h ∧ InfiniteOrder (f v) := by
  classical
  by_cases finite : IsOfFinOrder (f h)
  · obtain ⟨a,ka,ia,_⟩ := kernel_axis tf m wp f large act periodic [] (by simp)
    let transported := Axes.push (f h) (f a)
    have it : InfiniteOrder transported := MullerSchupp.ParentCosets.infinite_conj _ ia
    have all (z:G) (hz:z∈[f a,transported]) : InfiniteOrder z := by
      rcases List.mem_cons.mp hz with rfl|tail
      · exact ia
      · exact (List.mem_singleton.mp tail) ▸ it
    obtain ⟨b,kb,ib,avoid⟩ := kernel_axis tf m wp f large act periodic _ all
    have ab : ¬Related (f a) (f b) := fun r => avoid _ (by simp) (MullerSchupp.ParentCosets.related_symm r)
    obtain ⟨N,ok⟩ := torsion_splice tf m wp (f h) (f a) (f b) finite ia ib ab (avoid transported (by simp))
    exact ⟨a^N*b^N*h,by simp [ka,kb],by simpa using ok⟩
  · exact ⟨h,rfl,(infinite_iff _).mpr finite⟩

theorem avoid_representative (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) (act:F→*P) (periodic:∀x:F,IsOfFinOrder (act x))
    (h:F) (zs:List G) (live:∀z∈zs,InfiniteOrder z) :
    ∃v:F,act v=act h ∧ InfiniteOrder (f v) ∧ ∀z∈zs,¬Related (f v) z := by
  classical
  obtain ⟨w,same,iw⟩ := live_representative tf m wp f large act periodic h
  obtain ⟨t,kernel,it,avoid⟩ := kernel_axis tf m wp f large act periodic zs live
  let Z := {z:G // z∈zs}
  let _ : Finite Z := zs.finite_toSet.to_subtype
  let _ := Fintype.ofFinite Z
  choose K after using fun z:Z => eventually_avoid tf m wp (f w) z.val (f t) (live z.val z.property) it
    (fun r => avoid _ z.property (MullerSchupp.ParentCosets.related_symm r))
  let n := Finset.univ.sup K+1
  have ok (z:Z) : K z<n := Nat.lt_succ_of_le (Finset.le_sup (f:=K) (Finset.mem_univ z))
  let v := t^n*w*(t^n)⁻¹
  have repr : f v=MullerSchupp.ParentCosets.conj (f t^n) (f w) := by simp [v,raw_conj]
  exact ⟨v,by simp [v,kernel,same],repr ▸ MullerSchupp.ParentCosets.infinite_conj _ iw,fun z hz => repr ▸ after ⟨z,hz⟩ n (ok _)⟩

#print axioms avoid_representative
end WNPlane.FreeLift
