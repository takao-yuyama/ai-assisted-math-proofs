import OrdinaryDifferenceGrowth
import MarkedHeadTransfer
import NilpotentCenterReduction

/-! Restrict to the subgroup with the generators that witness its intrinsic
polynomial growth. The extra axis in the finite marking evaluates to 1. -/
namespace TreeAdjoiningLanguages.SubgroupPolynomial
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences MullerSchupp.PathGrowth TreeAdjoiningLanguages.IntrinsicWeakGrowth TreeAdjoiningLanguages.MarkedHeadTransfer
open MullerSchupp.CenterGeometry MullerSchupp.CenterCommensurator MullerSchupp.CheckedPathLanguages MullerSchupp.ParentCosets
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G : Type} [GroupLaw G]

private theorem represented {xs : List G} (w : List (Letter xs.length)) :
    IntrinsicBall xs w.length (read (eval (𝟙 : Carrier xs)) w).val := by
  induction w with
  | nil => exact ⟨0,Nat.le_refl _,[],by simp,rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨n,cap,vs,ok,prod,len⟩ := ih
    cases a with
    | axis sign =>
      refine ⟨n,by simp; omega,vs,ok,?_,len⟩
      cases sign
      · simpa only [MullerSchupp.GrammarDifferences.read,eval,GroupLaw.one_mul] using prod
      · have one_inv : ι (𝟙 : Carrier xs)=𝟙 := (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul 𝟙)).symm
        simpa only [MullerSchupp.GrammarDifferences.read,eval,one_inv,GroupLaw.one_mul] using prod
    | gen i sign =>
      let b := (eval (𝟙 : Carrier xs) (.gen i sign)).val
      have member : b ∈ signed xs := by
        cases sign
        · exact List.mem_append_left _ (List.get_mem _ i)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs.get i,List.get_mem _ i,rfl⟩)
      refine ⟨n+1,by simp; omega,b::vs,?_,?_,by simp [len]⟩
      · intro x hx
        exact (List.mem_cons.mp hx).elim (fun e => e ▸ member) (ok x)
      · change b ⋆ MullerSchupp.GroupComparisons.wordProduct vs=b ⋆ (read (eval (𝟙 : Carrier xs)) w).val
        rw [prod]

theorem poly_mark {xs : List G} {D d : Nat} (bound : ∀ r,
    ∃ ball : List G, ball.Nodup ∧ (∀ x, x ∈ ball ↔ IntrinsicBall xs r x) ∧
      ball.length ≤ D*(r+1)^d) :
    ∀ r, SmallAt (fun _ : Carrier xs => True) (alphabet (marking xs 𝟙)).metric D d r := by
  classical
  intro r vs nd members
  obtain ⟨ball,_,contains,cap⟩ := bound r
  have sub : vs.map Subtype.val ⊆ ball := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,eq,len⟩ := ((alphabet (marking xs 𝟙)).in_ball _ _).mp (members _ hv).2
    obtain ⟨n,hn,rep⟩ := represented w
    exact (contains _).mpr ⟨n,Nat.le_trans hn len,eq ▸ rep⟩
  have mapped : (vs.map Subtype.val).Nodup := nd.map Subtype.val (fun _ _ ne e => ne (Subtype.ext e))
  have le := mapped.length_le_of_subset sub
  simpa using Nat.le_trans le cap

theorem lift_vc {V : Subgroup G} {xs : List G} (spans : ∀ g, V.mem g ↔ Span xs g)
    (vc : VirtuallyCyclic (fun _ : Carrier xs => True)) : VirtuallyCyclic V.mem := by
  obtain ⟨z,_,rs,_,cover⟩ := vc
  have member (k : Carrier xs) : V.mem k.val := (spans _).mpr (TreeAdjoiningLanguages.NilpotentCenterReduction.span_iff.mpr k.property)
  refine ⟨z.val,member z,rs.map Subtype.val,?_,?_⟩
  · intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact member s
  · intro g hg
    let k : Carrier xs := ⟨g,TreeAdjoiningLanguages.NilpotentCenterReduction.span_iff.mp ((spans _).mp hg)⟩
    obtain ⟨r,hr,n,eq⟩ := cover k trivial
    refine ⟨r.val,List.mem_map.mpr ⟨r,hr,rfl⟩,n,?_⟩
    let π := MullerSchupp.CenterQuotient.includeSubgroup (subgroupOn xs)
    rcases eq with pos | neg
    · exact Or.inl (by have h := congrArg π.map pos; rw [π.mult,π.power] at h; exact h)
    · exact Or.inr (by have h := congrArg π.map neg; rw [π.mult,π.inverse,π.power] at h; exact h)

end TreeAdjoiningLanguages.SubgroupPolynomial
