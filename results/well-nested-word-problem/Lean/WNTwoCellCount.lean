import WNExchangeSample
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! A fixed intermediate interchange mask determines two coordinates of an
independent array of group elements after all other coordinates are specified. -/
namespace WellNestedWordProblem.TwoCellCount
open WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Sample WellNestedWordProblem.Exchange.Positions
variable {K U T G : Type} [Group G] [Fintype K] [Fintype U]

theorem card_bound (e : T→G) (keys : List K) (nd : keys.Nodup)
    (a b : K) (distinct : a ≠ b) (ma : a∈keys) (mb : b∈keys)
    (word : K → U → List T) (sep : ∀ j, Function.Injective (fun z => value e (word j z)))
    (E : Finset (K→U)) (flags : K→List Bool) (t : Bool)
    (pa : ∀z∈flags a,z=t) (pb : ∀z∈flags b,z= !t)
    (width : ∀ x ∈ E, ∀ j ∈ keys, (flags j).length = (word j (x j)).length)
    (one : ∀ x∈E, value e (keys.flatMap (fun j => word j (x j)))=1)
    (swap : ∀ x∈E, ∀ y∈E, value e (overlay (keys.flatMap flags)
       (keys.flatMap (fun j => word j (x j))) (keys.flatMap (fun j => word j (y j))))=1) :
    E.card ≤ (Fintype.card U)^(Fintype.card K-2) := by
  classical
  let P := {j : K // ¬(j=a ∨ j=b)}
  let project (x : E) (j : P) := x.val j.val
  have inj : Function.Injective project := by
    intro x y h
    have same (j : K) (ja : j≠a) (jb : j≠b) : x.val j = y.val j :=
      congrFun h ⟨j,not_or.mpr ⟨ja,jb⟩⟩
    let u := fun j => word j (x.val j)
    let v := fun j => word j (y.val j)
    have off (j) (_ : j∈keys) (ja : j≠a) (jb : j≠b) : u j=v j :=
      congrArg (word j) (same _ ja jb)
    have s := isolated_cells e keys nd a b ma mb flags u v (width _ x.property)
      (width _ y.property) t pa pb off
      ((one _ x.property).trans (swap _ x.property _ y.property).symm)
    have both : x.val a=y.val a ∧ x.val b=y.val b := by
      have close (c : K) (mc : c∈keys) (fixed : ∀ j∈keys, j≠c → u j=v j) : x.val c=y.val c :=
        sep c (only_one e keys nd c mc u v fixed ((one _ x.property).trans (one _ y.property).symm))
      cases t with
      | false =>
        have sb := sep b (show value e (u b)=value e (v b) from by simpa using s)
        refine ⟨close a ma ?_,sb⟩
        intro j hj ja
        by_cases jb : j=b
        · subst j; exact congrArg (word b) sb
        · exact off j hj ja jb
      | true =>
        have sa := sep a (show value e (u a)=value e (v a) from by simpa using s)
        refine ⟨sa,close b mb ?_⟩
        intro j hj jb
        by_cases ja : j=a
        · subst j; exact congrArg (word a) sa
        · exact off j hj ja jb
    apply Subtype.ext
    funext j
    by_cases ja : j=a
    · exact ja ▸ both.1
    by_cases jb : j=b
    · exact jb ▸ both.2
    exact same _ ja jb
  have cardP : Fintype.card P = Fintype.card K-2 := by
    simp only [P,Fintype.card_subtype_compl,Fintype.card_subtype_eq_or_eq_of_ne distinct]
  simpa [Fintype.card_fun,cardP] using Fintype.card_le_of_injective project inj

#print axioms card_bound
end WellNestedWordProblem.TwoCellCount
