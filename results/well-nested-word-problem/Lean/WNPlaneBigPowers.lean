import WNPlaneExpansionObstruction
import WNPlaneSignedRows
import WNCommensuratorGrowth
import HeadVirtuallyCyclic

/-! The independent big powers property, conditional on finiteness of
finitely generated torsion groups with well-nested word problem. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open WellNestedWordProblem.PowerRays (separated product)
open WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

private theorem three_le (w : List G) (pos : 0<w.length) (s : separated w)
    (inf : ∀g∈w,InfiniteOrder g) (unit : ∀n:ℕ,pure w n=1) : 3≤w.length := by
  have u := unit 1
  rw [pure_product] at u
  match w with
  | [] => simp at pos
  | [a] =>
    have ha := inf a (List.mem_singleton_self _) 1 (by decide)
    rw [natPow_project,pow_one] at ha
    exact False.elim (ha (by change a=(1:G); simpa using u))
  | [a,b] =>
    have eq : a=b⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using u)
    exact False.elim (s.1 (by rw [eq]; exact inverse_line b))
  | a::b::c::l => simp

theorem no_equal_identity {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (lines : MullerSchupp.ParentCosets.LocalLines G)
    (growth : ∀g:G,InfiniteOrder g→RelativePolynomial S (commensuratorSubgroup g)) (M₀ : ℕ) :
    NoShortIdentity G M₀ := by
  classical
  intro u upos _ usep ulive uunit
  let Bad (n : ℕ) := ∃w : List G,w.length=n ∧ 0<w.length ∧ separated w ∧ (∀g∈w,InfiniteOrder g) ∧ ∀t:ℕ,pure w t=1
  have someBad : ∃n,Bad n := ⟨u.length,u,rfl,upos,usep,ulive,uunit⟩
  let M := Nat.find someBad
  obtain ⟨w,lw,pos,sep,inf,unit⟩ := Nat.find_spec someBad
  have no : NoShortIdentity G M := fun v vp size vs vi vu =>
    Nat.find_min someBad size ⟨v,rfl,vp,vs,vi,vu⟩
  have h₃ := three_le w pos sep inf unit
  have double : separated (w++w) := by
    cases w with
    | nil => simp at pos
    | cons a tail =>
      have ne : tail ≠ [] := by rintro rfl; simp at h₃
      have eq := List.dropLast_append_getLast ne
      rw [←eq]
      apply double_sep
      · simpa only [eq,lw] using no
      · simpa only [eq] using sep
      · simpa only [eq] using inf
      · simpa only [eq] using unit
  let Z := {g : G // g∈(alphabet w).toFinset}
  let _ : Fintype Z := inferInstanceAs (Fintype (alphabet w).toFinset)
  let f : Z→G := Subtype.val
  have rows (z : Z) := signed_row w double unit z.val (List.mem_toFinset.mp z.property)
  choose l length inside s expansion using rows
  let k := M-1
  have len (z : Z) : (l z).length=k := by have h := length z; dsimp [k,M]; omega
  let step (z : Z) (i : Fin k) : Z :=
    ⟨(l z)[i.val]'(by rw [len]; exact i.isLt),List.mem_toFinset.mpr (inside z _ (List.getElem_mem _))⟩
  have realized (z : Z) : (List.finRange k).map (fun i => f (step z i))=l z := by
    apply List.ext_getElem
    · simp [len]
    · intro n h h'; simp [f,step]
  let roots (i : Fin w.length) : Z := ⟨w[i.val],List.mem_toFinset.mpr (List.mem_append_left _ (List.getElem_mem _))⟩
  have rmap : (List.finRange w.length).map (fun i => f (roots i))=w := by
    rw [←List.ofFn_eq_map]; exact List.ofFn_getElem
  refine Forest.substitution_obstruction m wp fin gen lines growth f (fun z => alphabet_live w inf _ (List.mem_toFinset.mp z.property))
    pos (by dsimp [k,M]; omega) (by dsimp [k,M]; omega) no roots ?_ step ?_
  · intro n
    have h := unit n
    rw [pure_product,←rmap,List.map_map] at h
    exact h
  · intro z
    dsimp only; rw [realized]
    refine ⟨expansion z,row_separation m wp fin gen lines no growth (f z) (l z) ?_ (s z) ?_ (expansion z)⟩
    · simp only [List.length_append,List.length_singleton,length,lw]; exact Nat.le_refl _
    · intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact alphabet_live w inf _ (inside z _ h)
      · obtain rfl := List.mem_singleton.mp h
        exact infinite_inverse (alphabet_live w inf z.val (List.mem_toFinset.mp z.property))

theorem big_powers_of_torsion (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) {n : ℕ} (a : Fin n→G) (pos : 0<n)
    (apart : separated ((List.finRange n).map a)) (inf : ∀i,InfiniteOrder (a i)) :
    ∃ B : ℕ,∀ x : Fin n→ℕ,(∀i,B<x i)→product a x (List.finRange n)≠1 := by
  classical
  by_contra! fail
  have co : ∀ B : ℕ,∃ x : Fin n→ℕ,product a x (List.finRange n)=1 ∧ ∀i,B<x i := by
    intro B; obtain ⟨x,b,eq⟩ := fail B; exact ⟨x,eq,b⟩
  obtain ⟨w,len,sep,live,unit⟩ := WellNestedWordProblem.PowerRays.equal_power_reduction m wp a apart inf co
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (fg_of_marking m)
  exact no_equal_identity m wp fin gen (TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp))
    (fun z h => WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp fin h) (n+1) w (len ▸ pos) (by omega) sep live unit

#print axioms big_powers_of_torsion
end WNPlane.ShortCoset
