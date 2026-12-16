import WNGeometryCubicalAction

/-! A wall score that changes sign across complements determines one
cube when the neutral walls have no strict inclusions. Every independent
choice of its neutral walls is an actual coherent orientation. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

structure Rank (seeds:List (Set G)) where
  score : Set G→Int
  neg : ∀U,score Uᶜ= -score U
  mono : ∀{U V},U⊆V→score U≤score V
  strict : ∀{U V},U∈orbits seeds→V∈orbits seeds→score U=0→score V=0→U⊆V→U=V
  zero : {U|U∈orbits seeds ∧ score U=0}.Finite
  misses : {U|U∈orbits seeds ∧ (1:G)∈U ∧ score U≤0}.Finite

namespace Rank
variable (r:Rank seeds)

noncomputable def flips : Finset (Set G) := by
  classical exact r.zero.toFinset.filter (fun U=>(1:G)∈U)

theorem in_flips (U:Set G) : U∈r.flips ↔ U∈orbits seeds ∧ r.score U=0 ∧ (1:G)∈U := by
  classical simp [flips,Set.Finite.mem_toFinset,and_assoc]

def chosen (S:Finset (Set G)) (U:Set G) : Prop := U∈orbits seeds ∧
    (0<r.score U ∨ (r.score U=0 ∧ (((1:G)∈U ∧ U∉S) ∨ Uᶜ∈S)))

private theorem opposite (S:Finset (Set G)) (sub:S⊆r.flips) (U:Set G) (wall:U∈orbits seeds) :
    r.chosen S Uᶜ ↔ ¬r.chosen S U := by
  have co := closed_compl seeds wall
  have f : U∈S→(1:G)∈U := fun h=>((r.in_flips U).mp (sub h)).2.2
  have b : Uᶜ∈S→(1:G)∉U := fun h=>((r.in_flips Uᶜ).mp (sub h)).2.2
  change _ ↔ _
  unfold chosen
  rw [r.neg,compl_compl]
  simp only [wall,co,true_and,Set.mem_compl_iff,Int.neg_pos,neg_eq_zero]
  rcases lt_trichotomy (r.score U) 0 with neg|zero|pos
  · simp [neg,neg.ne,not_lt_of_ge neg.le]
  · simp only [zero,lt_irrefl,false_or,true_and]; tauto
  · simp [pos,pos.ne',not_lt_of_ge pos.le]

def vertex (S:Finset (Set G)) (sub:S⊆r.flips) : Orientation seeds where
  chosen := {U|r.chosen S U}
  contained := fun _ h=>h.1
  opposite U w := r.opposite S sub U w
  coherent := by
    intro U hu V hv
    by_contra! apart
    have inc : U⊆Vᶜ := fun x hx=>apart x hx
    have mono := r.mono inc
    rw [r.neg] at mono
    have nonneg (W) (yes:r.chosen S W) : 0≤r.score W := yes.2.elim (fun h=>h.le) (fun h=>h.1.ge)
    have p := nonneg _ hu
    have q := nonneg _ hv
    have same : U=Vᶜ := r.strict hu.1 (closed_compl seeds hv.1) (by omega) (by rw [r.neg]; omega) inc
    exact ((r.opposite S sub V hv.1).mp (same ▸ hu)) hv

def Fits (v:Orientation seeds) := ∀U∈orbits seeds,0<r.score U→U∈v.chosen

theorem fits_vertex (S:Finset (Set G)) (sub:S⊆r.flips) : r.Fits (r.vertex S sub) :=
  fun _ w p=>⟨w,.inl p⟩

private theorem as_vertex (v:Orientation seeds) (fits:r.Fits v) :
    ∃(S:Finset (Set G)) (sub:S⊆r.flips),v=r.vertex S sub := by
  classical
  let S := r.flips.filter (fun U=>U∉v.chosen)
  let sub : S⊆r.flips := Finset.filter_subset ..
  refine ⟨S,sub,Orientation.ext_chosen ?_⟩
  ext U
  change U∈v.chosen ↔ r.chosen S U
  by_cases w:U∈orbits seeds
  · have co := closed_compl seeds w
    have opp := v.opposite U w
    have n := r.neg U
    by_cases positive:0<r.score U
    · exact ⟨fun _=>⟨w,Or.inl positive⟩,fun _=>fits U w positive⟩
    by_cases neg:r.score U<0
    · have no : U∉v.chosen := opp.mp (fits Uᶜ co (by omega))
      simp [chosen,w,no,positive,ne_of_lt neg]
    have zero : r.score U=0 := by omega
    simp only [chosen,w,positive,zero,true_and,false_or,S,Finset.mem_filter,r.in_flips,
      co,n,neg_zero,Set.mem_compl_iff,opp,not_not]
    tauto
  · exact ⟨fun h=>False.elim (w (v.contained h)),fun h=>False.elim (w h.1)⟩

noncomputable def cell : Finset (Orientation seeds) := by
  classical exact r.flips.powerset.attach.image (fun s=>r.vertex s.val (Finset.mem_powerset.mp s.property))

theorem mem_cell (v:Orientation seeds) : v∈r.cell ↔ r.Fits v := by
  classical
  constructor
  · intro h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact r.fits_vertex _ _
  · intro h
    obtain ⟨s,sub,eq⟩ := r.as_vertex v h
    exact Finset.mem_image.mpr ⟨⟨s,Finset.mem_powerset.mpr sub⟩,by simp,eq.symm⟩

private theorem flip (S:Finset (Set G)) (sub:S⊆r.flips) (U:Set G) :
    U∈(r.vertex S sub).chosen ↔ flipChoice (r.vertex ∅ (Finset.empty_subset _)) S U := by
  have yes : U∈S→U∈orbits seeds ∧ r.score U=0 ∧ (1:G)∈U := fun h=>(r.in_flips U).mp (sub h)
  have comp : Uᶜ∈S→U∈orbits seeds ∧ r.score U=0 ∧ (1:G)∉U := by
    intro h; obtain ⟨w,z,o⟩ := (r.in_flips Uᶜ).mp (sub h)
    exact ⟨by simpa using closed_compl seeds w,by rw [r.neg,neg_eq_zero] at z; exact z,o⟩
  change r.chosen S U ↔ (r.chosen ∅ U ∧ U∉S) ∨ Uᶜ∈S
  simp only [chosen,Finset.notMem_empty,not_false_eq_true,and_true,false_or,or_false]
  rcases lt_trichotomy (r.score U) 0 with n|z|p <;> aesop

theorem cube : IsDualCube r.cell := by
  classical
  let o := r.vertex ∅ (Finset.empty_subset _)
  refine ⟨o,(r.mem_cell o).mpr (r.fits_vertex ∅ (Finset.empty_subset _)),r.flips,?_,?_,?_⟩
  · intro U h; obtain ⟨wall,z,yes⟩ := (r.in_flips U).mp h
    exact ⟨wall,.inr ⟨z,.inl ⟨yes,by simp⟩⟩⟩
  · intro S sub; exact ⟨r.vertex S sub,(r.mem_cell _).mpr (r.fits_vertex S sub),r.flip S sub⟩
  · intro v h; obtain ⟨s,sub,rfl⟩ := r.as_vertex v ((r.mem_cell _).mp h)
    exact ⟨s,sub,r.flip s sub⟩

theorem in_component (v:Orientation seeds) (h:v∈r.cell) : (dualGraph seeds).Reachable (principal seeds 1) v := by
  apply Nonempty.intro (exact_walk (principal seeds 1) v ?_).choose
  apply r.misses.subset
  rintro U ⟨⟨wall,yes⟩,no⟩
  exact ⟨wall,yes,le_of_not_gt (fun pos=>no ((r.mem_cell _).mp h U wall pos))⟩

end Rank
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
