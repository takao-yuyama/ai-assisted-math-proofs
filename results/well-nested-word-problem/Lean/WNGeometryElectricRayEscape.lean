import WNGeometryPeripheralJump
import WNGeometryElectricBarrier

/-! An ordinary geodesic ray fails to escape all electric balls exactly
when it lies in a bounded ordinary neighbourhood of a single peripheral
left coset. Bounded relative balls need not be locally finite. -/
namespace WellNestedWordProblem.Geometry.ElectricAdmissible
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

def PeripheralRay (m:Marking ev) (P:Presentation A) (r:Nat→G) :=
  ∃g:G,∃j:J,∃R:Nat,∀n,∃h∈peripheralSubgroup P j,(wordDistance m).d (r n) (g*h)≤R

theorem escapes_balls (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (r:Nat→G) (base:r 0=1) (iso:∀i n,i ≤ n → (wordDistance m).d (r i) (r n)=n-i)
    (non:¬PeripheralRay m P r) (k:Nat) : ∀g:G,∃N,∀n,N ≤ n → k < (metric m P).d g (r n) := by
  classical
  let O := wordDistance m
  let E := metric m P
  have large (g:G) (j:J) (R:Nat) : ∃t,∀h∈peripheralSubgroup P j,R<O.d (r t) (g*h) := by
    by_contra! bound
    exact non ⟨g,j,R,bound⟩
  induction k with
  | zero =>
    intro g
    refine ⟨O.d 1 g+1,?_⟩
    intro n far
    by_contra! fail
    have ez : E.d g (r n)=0 := Nat.le_zero.mp fail
    obtain ⟨s⟩ := (geodesic_graph m P).segments g (r n)
    have last := s.finish
    change s.pt (E.d g (r n))=r n at last
    rw [ez,s.start] at last
    have orn := iso 0 n (Nat.zero_le _)
    rw [base,←last,Nat.sub_zero] at orn
    change O.d 1 g=n at orn
    omega
  | succ k ih =>
    intro g
    choose time radius short using (fun j=>first_peripheral_bounded m P sound big embedded C hyp r base iso g j (k+1) (large g j))
    let t := (P.tags.map time).sum
    let R := (P.tags.map radius).sum+1
    let F := MullerSchupp.Treewidth.finiteBall m g R
    choose tail outside using ih
    let maxTail := (F.map tail).sum
    refine ⟨t+maxTail+O.d 1 g+1,?_⟩
    intro n later
    by_contra! small
    change E.d g (r n)≤k+1 at small
    obtain ⟨s⟩ := (geodesic_graph m P).segments g (r n)
    have pos : 1≤E.d g (r n) := by
      by_contra! none
      have zero : E.d g (r n)=0 := by omega
      have last := s.finish; change s.pt (E.d g (r n))=r n at last; rw [zero,s.start] at last
      have ord := iso 0 n (Nat.zero_le _); rw [base,←last,Nat.sub_zero] at ord
      change O.d 1 g=n at ord; omega
    have bounded : O.d g (s.pt 1)≤R := by
      have step := (s.step 0 (by change 0<E.d g (r n); omega)).2
      rw [s.start] at step
      rcases step with ⟨a,e⟩|⟨j,p,hp,e⟩
      · have length := m.read_le [a]; change m.norm.len (ev a*1)≤1 at length; rw [mul_one] at length
        change s.pt 1=g*ev a at e; rw [e]
        change m.norm.len (g⁻¹*(g*ev a))≤R; rw [inv_mul_cancel_left]; dsimp [R]; omega
      · have admitted : time j≤t := List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem (P.allTags j))
        have jump := short j n (by omega) s pos small p hp e
        have cap : radius j≤(P.tags.map radius).sum :=
          List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem (P.allTags j))
        exact jump.trans (by dsimp [R]; omega)
    have member : s.pt 1∈F := MullerSchupp.Treewidth.contains_ball m g _ R bounded
    have wait : tail (s.pt 1)≤maxTail := List.single_le_sum (fun v _=>Nat.zero_le v) _ (List.mem_map_of_mem member)
    have contradiction := outside (s.pt 1) n (by omega)
    have rest := s.exactDist 1 (E.d g (r n)) pos le_rfl
    change E.d (s.pt 1) (s.pt (E.d g (r n)))=E.d g (r n)-1 at rest
    rw [s.finish] at rest
    change k<E.d (s.pt 1) (r n) at contradiction
    omega

theorem electric_escape_iff (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (r:Nat→G) (base:r 0=1) (iso:∀i n,i ≤ n → (wordDistance m).d (r i) (r n)=n-i) :
    (∀k:Nat,∃N,∀n,N ≤ n → k<(metric m P).d 1 (r n)) ↔ ¬PeripheralRay m P r := by
  constructor
  · rintro escape ⟨g,j,R,bound⟩
    let E := metric m P
    obtain ⟨n,out⟩ := escape (E.d 1 g+1+R)
    obtain ⟨h,hh,near⟩ := bound n
    have gap := out n le_rfl
    have step := tagged_edge_length m P (x:=g) (y:=g*h) (.inr ⟨j,h,hh,rfl⟩)
    have ord := ElectricTracking.contracting m P (r n) (g*h)
    have first := E.triangle 1 g (g*h); have second := E.triangle 1 (g*h) (r n)
    rw [E.symm (g*h) (r n)] at second
    change E.d g (g*h)≤1 at step
    change E.d 1 g+1+R<E.d 1 (r n) at gap
    change E.d (r n) (g*h)≤_ at ord
    have close : E.d (r n) (g*h)≤R := ord.trans near
    omega
  · intro non k; exact escapes_balls m P sound big embedded C hyp r base iso non k 1

#print axioms electric_escape_iff
end WellNestedWordProblem.Geometry.ElectricAdmissible
