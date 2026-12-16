import WNCyclicUndistorted
import WNPlaneTransport
import WNPlaneNilpotent
import CenterCommensurator

/-! Balanced conjugate exponents for an arbitrary finite marking. Local
virtual cyclicity is reduced to the torsion-group step by an actual
quotient grammar and an explicit plane embedding. -/
namespace WNPlane
open WellNestedMCFG
open MullerSchupp.GroupComparisons (GroupLaw)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (pow conj UpToInv InfiniteOrder)
open MullerSchupp.CyclicWeightCoordinates (zpow)

theorem symmetric_distortion {G T : Type} [GroupLaw G] {ev : T→G} (m : Marking ev)
    (wn : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) (a : G) (inf : InfiniteOrder a) :
    ∃ C, ∀ n, n ≤ C+C*(TreeAdjoiningLanguages.MonoidWordMarking.symmetrize m).norm.len (pow a n) := by
  let v := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize m
  let vm := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric v
  have wh := (same_marking m vm).mp wn
  obtain ⟨C,bound⟩ := WellNestedWordProblem.CyclicUndistorted.undistorted vm wh a inf
  refine ⟨C,fun n => ?_⟩
  obtain ⟨w,he,len⟩ := v.shortest (pow a n)
  simpa only [len,Nat.mul_add,Nat.mul_one,Nat.add_comm] using bound n w he

theorem balanced {G T : Type} [GroupLaw G] {ev : T→G} (m : Marking ev)
    (wn : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) (a : G) (inf : InfiniteOrder a)
    {p q : ℕ} {g : G} (eq : UpToInv (pow a p) (pow (conj g a) q)) : p=q := by
  obtain ⟨C,b⟩ := symmetric_distortion m wn a inf
  exact MullerSchupp.CenterGeometry.conjugate_exponents _ _ b eq

theorem balanced_int {G T : Type} [GroupLaw G] {ev : T→G} (m : Marking ev)
    (wn : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) (a : G) (inf : InfiniteOrder a)
    {p q : ℤ} {g : G} (eq : zpow a p = conj g (zpow a q)) : p.natAbs=q.natAbs := by
  apply balanced m wn a inf (g := g)
  cases p <;> cases q <;>
    simp only [zpow,MullerSchupp.ParentCosets.pow_inv,MullerSchupp.ParentCosets.conj_inv,MullerSchupp.ParentCosets.conj_pow] at eq
  · exact Or.inl eq
  · exact Or.inr eq
  · exact Or.inr (by simpa [MullerSchupp.PathGrowth.inv_invol] using congrArg GroupLaw.inv eq)
  · exact Or.inl (by simpa [MullerSchupp.PathGrowth.inv_invol] using congrArg GroupLaw.inv eq)

/-- The separate infinite-torsion problem, in the same grammar and marking
model as the classification. -/
def TorsionFiniteWP : Prop :=
  ∀ (Y U : Type) [Group Y] (v : U→Y) (_m : @Marking Y U (projectLaw Y) v),
    IsWellNestedMCFL {w | @read U Y (projectLaw Y) v w=1} → IsMulTorsion Y → Finite Y

attribute [local instance] projectInstance

theorem fg_marking (X : Type) [Group X] [Group.FG X] :
    ∃ (T : Type) (v : T→X), Nonempty (Marking v) := by
  classical
  have fg := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG X))
  obtain ⟨s,hs⟩ := fg
  let v : {x // x∈s} → X := Subtype.val
  refine ⟨_,v,⟨⟨s.attach.toList,fun x => by simp,?_⟩⟩⟩
  intro x
  have inS : x ∈ Submonoid.closure (s : Set X) := hs ▸ Submonoid.mem_top x
  induction inS using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩],mul_one _⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx; obtain ⟨w,rfl⟩ := hy
    exact ⟨u++w,MullerSchupp.GrammarDifferences.read_append v u w⟩

private def lettersZ {X : Type} [Group X] (z : X) : Bool → X := fun b => if b then z⁻¹ else z

private theorem signed_power {X : Type} [Group X] (z : X) (b : Bool) (n : ℕ) :
    read (lettersZ z) (List.replicate n b) = (lettersZ z b)^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [List.replicate_succ]; change _ * read _ _ = _; rw [ih,pow_succ']

theorem zpow_spelling {X : Type} [Group X] (z : X) (i : ℤ) :
    ∃ w, read (lettersZ z) w=z^i := by
  cases i with
  | ofNat n => exact ⟨List.replicate n false,by simp [signed_power,lettersZ]⟩
  | negSucc n =>
    exact ⟨List.replicate (n+1) true,by simp [signed_power,lettersZ,zpow_negSucc,inv_pow]⟩

/-- The cyclic central quotient has a genuine well-nested grammar over
the projected marking and has finite order if the torsion step holds. -/
theorem central_axis_index (tf : TorsionFiniteWP) {X T : Type} [Group X] {ev : T→X}
    (m : Marking ev) (wn : IsWellNestedMCFL {w | read ev w=1}) (z : X)
    (order : Function.Injective (fun n : ℤ => z^n)) (center : ∀x,Commute z x) :
    (Subgroup.zpowers z).FiniteIndex := by
  let N := Subgroup.zpowers z
  let _ : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr
    (Subgroup.mem_center_iff.mpr (fun x => (center x).symm)))
  let π := QuotientGroup.mk' N
  have kill : π z=1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers _)
  let val := π ∘ ev
  have proj (w : List T) : read val w=π (read ev w) := by
    induction w with | nil => exact π.map_one.symm | cons a w ih => change _ * read val w = π (_*_); rw [ih,π.map_mul]; rfl
  let mark : Marking val := ⟨m.letters,m.all,fun q => by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨w,rfl⟩ := m.generates x
    exact ⟨w,proj w⟩⟩
  have lang := quotient_word_problem m π (QuotientGroup.mk'_surjective N) π.map_one π.map_mul
    [false,true] (fun b => by cases b <;> simp) (lettersZ z) (fun b => by change π (lettersZ z b)=1; cases b <;> simp [lettersZ,kill])
    (fun x hx => by obtain ⟨i,hi⟩ := (QuotientGroup.eq_one_iff x).mp hx; exact hi ▸ zpow_spelling z i)
    val m.letters m.all wn
  have tors : IsMulTorsion (X ⧸ N) := by
    intro y
    by_contra inf
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    exact no_plane m wn (plane_of_axis_and_projection π z x order (center x) kill
      (injective_zpow_iff_not_isOfFinOrder.mpr inf))
  exact N.finiteIndex_iff_finite_quotient.mpr (tf _ _ _ mark lang tors)

theorem closure_iff {X : Type} [Group X] (xs : List X) (x : X) :
    x∈Subgroup.closure {a | a∈xs} ↔ MullerSchupp.CheckedPathLanguages.Generated xs x := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact .letter hx
    | one => exact .one
    | mul _ _ _ _ ha hb => exact .mul ha hb
    | inv _ _ ha => exact .inv ha
  · intro h
    induction h with
    | letter h => exact Subgroup.subset_closure h
    | one => exact Subgroup.one_mem _
    | mul _ _ ha hb => exact Subgroup.mul_mem _ ha hb
    | inv _ ha => exact Subgroup.inv_mem _ ha

theorem natPow_project {X : Type} [Group X] (z : X) (n : ℕ) : pow z n = z^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => change pow z n * z = _; rw [ih,pow_succ]

private theorem intPow_project {X : Type} [Group X] (z : X) (n : ℤ) : zpow z n = z^n := by
  cases n with
  | ofNat n => exact (natPow_project z n).trans (zpow_natCast _ _).symm
  | negSucc n =>
    change pow z⁻¹ (n+1) = _
    simp [natPow_project, zpow_negSucc,inv_pow]

theorem central_finite_index_of_torsion (tf : TorsionFiniteWP) {X T : Type} [Group X]
    {ev : T→X} (m : Marking ev) (wn : IsWellNestedMCFL {w | read ev w=1}) :
    MullerSchupp.CenterCommensurator.CentralFiniteIndex X := by
  classical
  intro xs z z_generated inf fixes
  let H := Subgroup.closure {a : X | a∈xs}
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr ⟨xs.toFinset,by simp [H]⟩
  let zz : H := ⟨z,(closure_iff xs z).mpr z_generated⟩
  have center (x : H) : Commute zz x := by
    apply Subtype.ext
    change z*x.val=x.val*z
    have commute_each (a : X) (ha : a∈xs) : Commute z a := by
      have eq := fixes a ha
      change a*z*a⁻¹=z at eq
      exact (by simpa [mul_assoc] using congrArg (fun y => y*a) eq.symm : z*a=a*z)
    have all (y : X) (gen : MullerSchupp.CheckedPathLanguages.Generated xs y) : Commute z y := by
      induction gen with
      | one => exact Commute.one_right z
      | letter ha => exact commute_each _ ha
      | mul _ _ ha hb => exact ha.mul_right hb
      | inv _ ha => exact ha.inv_right
    exact (all _ ((closure_iff xs x.val).mp x.property)).eq
  have order : Function.Injective (fun n : ℤ => zz^n) := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr
    intro fin
    obtain ⟨n,hn,he⟩ := fin.exists_pow_eq_one
    exact inf n hn ((natPow_project z n).trans (congrArg Subtype.val he))
  obtain ⟨U,v,⟨mv⟩⟩ := fg_marking H
  have wh := subgroup_word_problem m mv.letters mv.all H.subtype Subtype.val_injective H.subtype.map_one H.subtype.map_mul wn (val := v)
  let _ := central_axis_index tf mv wh zz order center
  obtain ⟨rs,cover⟩ := right_reps (Subgroup.zpowers zz)
  refine ⟨rs.map Subtype.val,?_⟩
  intro x hx
  let xx : H := ⟨x,(closure_iff xs _).mpr hx⟩
  obtain ⟨r,hr,⟨i,hi⟩⟩ := cover xx
  have he : z^i = x*(r:X)⁻¹ := congrArg Subtype.val hi
  refine ⟨(r:X),List.mem_map_of_mem hr,i,?_⟩
  change x=zpow z i * (r:X)
  rw [intPow_project,he,inv_mul_cancel_right]

/-- The remaining premise is the first application of the independent
torsion-group theorem from §2 of the paper. -/
theorem locally_vc_commensurator_of_torsion (tf : TorsionFiniteWP) {X T : Type} [Group X]
    {ev : T→X} (m : Marking ev) (wn : IsWellNestedMCFL {w | read ev w=1})
    (z : X) (inf : InfiniteOrder z) : MullerSchupp.CheckedPathLanguages.LocallyVC (MullerSchupp.ParentCosets.commensurator z) := by
  obtain ⟨_,bound⟩ := symmetric_distortion m wn z inf
  exact MullerSchupp.CenterCommensurator.local_vc (central_finite_index_of_torsion tf m wn) _ z inf bound

#print axioms balanced_int
#print axioms locally_vc_commensurator_of_torsion
end WNPlane
