import WNGeometryCubicalAction

/-! The finite orbit of the identity supplies a translation-invariant
primary majority. Ties occur only among finitely many walls. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

def Discrete (seeds:List (Set G)) :=
  ∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite

noncomputable def supporters (F:Subgroup G) [Fintype F] (U:Set G) : Finset F := by
  classical exact Finset.univ.filter (fun g:F=>g.val∈U)

theorem supports (F:Subgroup G) [Fintype F] (U:Set G) (g:F) : g∈supporters F U ↔ g.val∈U := by
  classical simp [supporters]

noncomputable def votes (F:Subgroup G) [Fintype F] (U:Set G) : Int :=
  ((supporters F U).card:Int)-(supporters F Uᶜ).card

theorem votes_neg (F:Subgroup G) [Fintype F] (U:Set G) : votes F Uᶜ= -votes F U := by simp [votes]

theorem votes_mono (F:Subgroup G) [Fintype F] {U V:Set G} (inc:U⊆V) : votes F U≤votes F V := by
  have mon {A B:Set G} (h:A⊆B) : supporters F A⊆supporters F B := fun x hx=>(supports ..).mpr (h ((supports ..).mp hx))
  unfold votes
  have p := Finset.card_le_card (mon inc)
  have q := Finset.card_le_card (mon (Set.compl_subset_compl.mpr inc))
  omega

theorem supporters_shift (F:Subgroup G) [Fintype F] (h:F) (U:Set G) :
    (supporters F (shifted h.val U)).card=(supporters F U).card := by
  classical
  apply Finset.card_bij (fun x _=>h⁻¹*x)
  · intro x hx; exact (supports F U _).mpr ((supports F (shifted h.val U) x).mp hx)
  · intro a _ b _ eq; exact mul_left_cancel eq
  · intro b hb
    refine ⟨h*b,?_,by group⟩
    apply (supports ..).mpr
    change h.val⁻¹*(h.val*b.val)∈U
    simpa using (supports ..).mp hb

theorem votes_shift (F:Subgroup G) [Fintype F] (h:F) (U:Set G) : votes F (shifted h.val U)=votes F U := by
  rw [votes,←shifted_compl,supporters_shift,supporters_shift]; rfl

def active (F:Subgroup G) (seeds:List (Set G)) : Set (Set G) :=
  {U|U∈orbits seeds ∧ ∃x:F,changes (1:G) x.val U}

theorem finite_active (F:Subgroup G) [Finite F] (disc:Discrete seeds) : (active F seeds).Finite := by
  apply (Set.finite_iUnion (fun x:F=>disc 1 x.val)).subset
  rintro U ⟨w,x,c⟩; exact Set.mem_iUnion.mpr ⟨x,w,c⟩

theorem positive_of_constant (F:Subgroup G) [Fintype F] (U:Set G) (one:(1:G)∈U)
    (all:∀x:F,(x:G)∈U) : 0<votes F U := by
  classical
  have emp : supporters F Uᶜ=∅ := by ext x; simp [supports,all x]
  have pos := Finset.card_pos.mpr (show (supporters F U).Nonempty from ⟨1,(supports ..).mpr one⟩)
  rw [votes,emp,Finset.card_empty]; omega

theorem absent_constant (F:Subgroup G) [Fintype F] {U:Set G} (w:U∈orbits seeds)
    (no:U∉active F seeds) : ((1:G)∈U→0<votes F U) ∧ ((1:G)∉U→votes F U<0) := by
  have const (x:F) : (1:G)∈U ↔ x.val∈U := by by_contra h; exact no ⟨w,x,h⟩
  refine ⟨fun yes=>positive_of_constant F U yes (fun x=>(const x).mp yes),?_⟩
  intro outside
  have p := positive_of_constant F Uᶜ outside (fun x hx=>outside ((const x).mpr hx))
  rw [votes_neg] at p; omega

def tied (F:Subgroup G) [Fintype F] (seeds:List (Set G)) := {U|U∈orbits seeds ∧ votes F U=0}

theorem finite_tied (F:Subgroup G) [Fintype F] (disc:Discrete seeds) : (tied F seeds).Finite := by
  apply (finite_active F disc).subset
  rintro U ⟨w,z⟩; by_contra absent
  have c := absent_constant F w absent
  by_cases one:(1:G)∈U
  · exact (c.1 one).ne z.symm
  · exact (c.2 one).ne z

theorem tied_shift (F:Subgroup G) [Fintype F] (h:F) (U:Set G) :
    shifted h.val U∈tied F seeds ↔ U∈tied F seeds := by
  change (_∈orbits seeds ∧ votes F _=0) ↔ _
  rw [votes_shift]
  exact ⟨fun p=>⟨by simpa using shift_orbit seeds h.val⁻¹ p.1,p.2⟩,
    fun p=>⟨shift_orbit seeds h.val p.1,p.2⟩⟩

#print axioms finite_tied
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
