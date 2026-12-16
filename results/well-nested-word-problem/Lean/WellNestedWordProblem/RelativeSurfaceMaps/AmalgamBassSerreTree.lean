import WellNestedWordProblem.RelativeSurfaceMaps.AmalgamCosetNormalForms
import WellNestedWordProblem.RelativeSurfaceMaps.RootedFromLevels
import WNPlaneCyclic

/-! The subdivided Bass–Serre tree of an amalgam. The vertices are
edge cosets and vertex cosets. Their heights come from the normal
forms of inverse representatives. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree

open Monoid PushoutI MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance

variable {K C : Type} [Group C] {F : K → Type} [∀ i, Group (F i)]
variable (φ : ∀ i, C →* F i)
local notation "H" => PushoutI φ

abbrev Vertex := Middle φ ⊕ (Σ i, Endpoint φ i)

def atMiddle (m : Middle φ) : Vertex φ := .inl m

def atEndpoint (i : K) (v : Endpoint φ i) : Vertex φ := .inr ⟨i,v⟩

def Adj : Vertex φ → Vertex φ → Prop
  | .inl m,.inr ⟨i,v⟩ => target φ i m = v
  | .inr ⟨i,v⟩,.inl m => target φ i m = v
  | _,_ => False

def move (g : H) : Vertex φ → Vertex φ
  | .inl m => .inl (g • m)
  | .inr ⟨i,v⟩ => .inr ⟨i,g • v⟩

theorem move_adjacency (g : H) {x y : Vertex φ} (edge : Adj φ x y) :
    Adj φ (move φ g x) (move φ g y) := by
  rcases x with a | ⟨i,a⟩ <;> rcases y with b | ⟨j,b⟩
  · exact edge
  · change target φ j a = b at edge
    change target φ j (g • a) = g • b
    rw [target_move, edge]
  · change target φ i b = a at edge
    change target φ i (g • b) = g • a
    rw [target_move, edge]
  · exact edge

variable [DecidableEq K] [∀ i, DecidableEq (F i)]
variable (d : NormalWord.Transversal φ)

noncomputable def height : Vertex φ → ℕ
  | .inl m => 2 * (middleWord φ d m).toList.length
  | .inr ⟨i,v⟩ => 2 * (endpointWord φ d i v).toList.length + 1

private theorem incidence_levels (m : Middle φ) (i : K) :
    let x := height φ d (atMiddle φ m)
    let y := height φ d (atEndpoint φ i (target φ i m))
    ((middleWord φ d m).fstIdx = some i ∧ y + 1 = x) ∨
      ((middleWord φ d m).fstIdx ≠ some i ∧ x + 1 = y) := by
  dsimp only
  let w := middleWord φ d m
  change (_ ∧ (2 * (endpointWord φ d i (target φ i m)).toList.length + 1) + 1 =
    2 * w.toList.length) ∨ (_ ∧ 2 * w.toList.length + 1 =
    2 * (endpointWord φ d i (target φ i m)).toList.length + 1)
  rw [target_word]
  by_cases first : w.fstIdx = some i
  · have lengths : (truncateWord i (middleWord φ d m)).toList.length + 1 =
        (middleWord φ d m).toList.length := truncate_length i first
    exact Or.inl ⟨first,by dsimp [w]; omega⟩
  · exact Or.inr ⟨first,by rw [truncate_of_first_ne i first]⟩

private theorem unique_lower_endpoint (m : Middle φ)
    (nr : m ≠ middle φ 1) :
    ∃! y, Adj φ (atMiddle φ m) y ∧ height φ d y + 1 = height φ d (atMiddle φ m) := by
  let w := middleWord φ d m
  have nonempty : w.toList ≠ [] := by
    intro empty
    apply nr
    apply middleWord_injective φ d
    rw [middleWord_root]
    exact CoprodI.Word.ext empty
  obtain ⟨a,l,read⟩ := List.exists_cons_of_ne_nil nonempty
  let i := a.1
  have atFirst : w.fstIdx = some i := by simp [CoprodI.Word.fstIdx,read,i]
  have lower : height φ d (atEndpoint φ i (target φ i m)) + 1 = height φ d (atMiddle φ m) := by
    rcases incidence_levels φ d m i with left | right
    · exact left.2
    · exact (right.1 atFirst).elim
  refine ⟨atEndpoint φ i (target φ i m), ⟨rfl,lower⟩,?_⟩
  rintro (a | ⟨j,v⟩) ⟨ed,down⟩
  · exact ed.elim
  · change target φ j m = v at ed
    subst v
    have atJ : w.fstIdx = some j := by
      rcases incidence_levels φ d m j with yes | no
      · exact yes.1
      · have up := no.2
        change height φ d (atEndpoint φ j (target φ j m)) + 1 = height φ d (atMiddle φ m) at down
        omega
    have same := Option.some.inj (atJ.symm.trans atFirst)
    subst j
    rfl

private theorem unique_lower_middle (i : K) (v : Endpoint φ i) :
    ∃! y, Adj φ (atEndpoint φ i v) y ∧ height φ d y + 1 = height φ d (atEndpoint φ i v) := by
  obtain ⟨m,edge,reads⟩ := middle_for_endpoint φ d i v
  refine ⟨atMiddle φ m,⟨edge,?_⟩,?_⟩
  · change 2 * (middleWord φ d m).toList.length + 1 = 2 * (endpointWord φ d i v).toList.length + 1
    rw [reads]
  rintro (m' | ⟨j,v'⟩) ⟨ed,lower⟩
  · change target φ i m' = v at ed
    have different : (middleWord φ d m').fstIdx ≠ some i := by
      rcases incidence_levels φ d m' i with lowerEnd | lowerMid
      · have up := lowerEnd.2
        rw [ed] at up
        change height φ d (atMiddle φ m') + 1 = height φ d (atEndpoint φ i v) at lower
        omega
      · exact lowerMid.1
    have reads' : endpointWord φ d i v = middleWord φ d m' := by
      rw [← ed,target_word,truncate_of_first_ne i different]
    exact congrArg (atMiddle φ) (middleWord_injective φ d (reads'.symm.trans reads.symm))
  · exact ed.elim

noncomputable def levels : Levels (Adj φ) where
  root := atMiddle φ (middle φ 1)
  height := height φ d
  root_zero := congrArg (fun w : CoprodI.Word F => 2 * w.toList.length) (middleWord_root φ d)
  zero_root v h := by
    rcases v with m | ⟨i,v⟩
    · change 2 * (middleWord φ d m).toList.length = 0 at h
      apply congrArg (atMiddle φ)
      apply middleWord_injective φ d
      rw [middleWord_root]
      exact CoprodI.Word.ext (List.length_eq_zero_iff.mp (by omega))
    · change 2 * (endpointWord φ d i v).toList.length + 1 = 0 at h
      omega
  symmetric {v w} edge := by
    rcases v with m | ⟨i,u⟩ <;> rcases w with n | ⟨j,v⟩ <;> exact edge
  step {v w} edge := by
    rcases v with m | ⟨i,u⟩ <;> rcases w with n | ⟨j,v⟩
    · exact edge.elim
    · change target φ j m = v at edge
      subst v
      exact (incidence_levels φ d m j).imp And.right And.right
    · change target φ i n = u at edge
      subst u
      exact ((incidence_levels φ d n i).imp And.right And.right).symm
    · exact edge.elim
  down v nv := by
    rcases v with m | ⟨i,u⟩
    · exact unique_lower_endpoint φ d m (fun eq => nv (congrArg (atMiddle φ) eq))
    · exact unique_lower_middle φ d i u

noncomputable abbrev tree := (levels φ d).rooted

theorem adjacent_iff {v w : Vertex φ} : (tree φ d).Adj v w ↔ Adj φ v w :=
  (levels φ d).adjacency

noncomputable def action : MullerSchupp.GroupTree.Action H (Vertex φ) (tree φ d) :=
  (levels φ d).action (move φ)
    (by rintro (m | ⟨i,v⟩) <;> simp [move,show (MullerSchupp.GroupComparisons.GroupLaw.one : H) = 1 from rfl])
    (by intro g h v; rcases v with m | ⟨i,u⟩ <;> simp [move,show MullerSchupp.GroupComparisons.GroupLaw.mul g h = g*h from rfl,mul_smul])
    (move_adjacency φ)

@[simp] theorem action_act (g : H) (v : Vertex φ) : (action φ d).act g v = move φ g v := rfl

end WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree.adjacent_iff
