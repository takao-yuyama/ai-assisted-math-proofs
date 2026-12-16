import WNPlanePrefixDirections
import WNPlaneActiveDirections
import WNPlaneCyclicMinimal

/-! A reduced row followed by its parent inverse gives exactly the
separation conditions required by the rooted tree obstruction. -/
namespace WNPlane.ShortCoset
open ActiveDirections
open MullerSchupp.ParentCosets (Related InfiniteOrder conj pow)
open WellNestedWordProblem.PowerRays (separated)
open WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I G T : Type} [Group G]

theorem full_prefix (f : I→G) (cs : List I) (n : ℕ) :
    full (fun i => (f i)^n) f 1 cs=prefixDirections (cs.map f) n := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    rw [List.map_cons,directions_cons]
    change conj 1 (f i) :: transported _ _ (1*(f i)^n) cs=_
    rw [show conj (1:G) (f i)=f i from MullerSchupp.ParentCosets.one_conj _,one_mul,from_one,←ih,natPow_project]
    rfl

theorem directions_last (w : List G) (z : G) (n : ℕ) :
    prefixDirections (w++[z]) n=prefixDirections w n++[conj (pure w n) z] := by
  induction w with
  | nil => simp [prefixDirections,positions,positions.go,pure,MullerSchupp.ParentCosets.one_conj]
  | cons a w ih =>
    simp only [List.cons_append,directions_cons,ih,List.map_append,List.map_cons,List.map_nil,List.cons.injEq,true_and]
    rw [←MullerSchupp.ParentCosets.conj_comp]
    rfl

theorem row_separation {ev:T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (local_ : MullerSchupp.ParentCosets.LocalLines G)
    {M : ℕ} (no : NoShortIdentity G M)
    (growth : ∀z:G,InfiniteOrder z→RelativePolynomial S (commensuratorSubgroup z))
    (x : G) (w : List G) (length : (w++[x⁻¹]).length≤M)
    (s : separated (w++[x⁻¹])) (live : ∀g∈w++[x⁻¹],InfiniteOrder g)
    (expansion : ∀n:ℕ,pure w n=x^n) :
    ∃ B : ℕ,∀n>B, (prefixDirections w n).Pairwise (fun a b => ¬Related a b) ∧
      ∀v∈prefixDirections w n,¬Related x v := by
  obtain ⟨B,all⟩ := prefix_separation m wp fin gen local_ no _ length (fun z hz => growth z (live _ hz)) s live
  refine ⟨B,fun n hn => ?_⟩
  have H := all n hn
  rw [directions_last,expansion,List.pairwise_append] at H
  have e : conj (x^n) x⁻¹=x⁻¹ := by
    change x^n*x⁻¹*(x^n)⁻¹=x⁻¹
    rw [(((Commute.refl x).pow_left n).inv_right).eq,mul_inv_cancel_right]
  refine ⟨H.1,fun v hv rel => ?_⟩
  exact H.2.2 v hv _ (List.mem_singleton_self _) (e.symm ▸ MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm rel) (MullerSchupp.ParentCosets.related_symm (inverse_line x)))

#print axioms row_separation
end WNPlane.ShortCoset
