import WNPlaneEvaluationDetection

/-! A single evaluation separates any prescribed finite list of
nontrivial free-product elements from the identity. In fact every
sufficiently large power of a single parameter separates them. -/
namespace WNPlane.EvaluationProduct
open Monoid.CoprodI ShortCoset WellNestedWordProblem.PowerRays
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I J T : Type} [Group F] [Group G] [Group.FG F]

private theorem combine {A : Type} (p : A→ℕ→Prop) (s : List A)
    (each : ∀v∈s,∃B:ℕ,∀n,B<n→p v n) : ∃K:ℕ,∀n,K<n→∀v∈s,p v n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons v s ih =>
    obtain ⟨B,head⟩ := each v (List.mem_cons_self ..)
    obtain ⟨C,tail⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    refine ⟨max B C,?_⟩
    intro n h x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact head n (lt_of_le_of_lt (le_max_left ..) h)
    · exact tail n (lt_of_le_of_lt (le_max_right ..) h) x mem

theorem discriminate (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (D:Data F G I J) (vs:List (Product F I J)) (non:∀v∈vs,v≠1) :
    ∃h:F,∃B:ℕ,∀n,B<n→∀v∈vs,evaluate D.maps D.axes (h^n) v≠1 := by
  classical
  let words (v : Product F I J) := (Word.equiv v).toList
  let support := vs.flatMap words
  have ne (s : Letter F I J) (hs:s∈support) : s.2≠1 := by
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hs
    exact (Word.equiv v).ne_one _ hv
  obtain ⟨h,chosen⟩ := choose_support tf m wp D.maps D.map_large D.distinct D.axes D.live D.different support ne [] (by simp)
  refine ⟨h,combine (fun v n => evaluate D.maps D.axes (h^n) v≠1) vs ?_⟩
  intro v hv
  let w := Word.equiv v
  have repr : w.prod=v := Word.equiv.symm_apply_apply v
  have sub (s : Letter F I J) (hs:s∈w.toList) : s∈support := List.mem_flatMap.mpr ⟨v,hv,hs⟩
  have good : Chosen D.maps D.axes w.toList [] h := ⟨fun s hs => chosen.live s (sub s hs),
    fun s hs => chosen.direction s (sub s hs),fun s hs t ht => chosen.apart s (sub s hs) t (sub t ht),
    fun s hs => chosen.outside_ s (sub s hs)⟩
  let l := w.toList.map (atPoint D.maps D.axes h)
  have pos : 0<l.length := by
    apply List.length_pos_iff.mpr
    intro empty
    apply non v hv
    rw [←repr]; simp [Word.prod,List.map_eq_nil_iff.mp empty]
  let lab (i : Fin l.length) := l[i.val]
  have full : (List.finRange l.length).map lab=l := by rw [←List.ofFn_eq_map]; exact List.ofFn_getElem
  have live (i : Fin l.length) : MullerSchupp.ParentCosets.InfiniteOrder (lab i) := by
    have mem : lab i∈l := List.getElem_mem i.isLt
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
    exact eq ▸ good.live _ hs
  obtain ⟨B,big⟩ := big_powers_of_torsion tf m wp lab pos (by rw [full]; exact sep good) live
  refine ⟨B,?_⟩
  intro n hn
  have ex := big (fun _ => n) (fun _ => hn)
  have convert (is : List (Fin l.length)) : product lab (fun _ => n) is=pure (is.map lab) n := by
    induction is with
    | nil => rfl
    | cons i is ih => change MullerSchupp.ParentCosets.pow _ _*product _ _ _=MullerSchupp.ParentCosets.pow _ _*_; rw [ih]; rfl
  rw [convert,full] at ex
  rw [←repr,evaluation_power]
  exact ex

#print axioms discriminate
end WNPlane.EvaluationProduct
