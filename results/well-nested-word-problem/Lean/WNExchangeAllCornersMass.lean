import WNExchangeDonorModel

/-! Bound the probability of the original signed equation by the success
mass of the padded grammatical field. Both auxiliary coordinates at each
node and every column retain their original independent laws. -/
namespace WellNestedWordProblem.Exchange.AllCornersMass
open WellNestedWordProblem.Exchange.DonorModel WellNestedWordProblem.Exchange.FieldBaseline WellNestedWordProblem.Exchange.RoleLaw WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.PaddedModel
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.HeavyField WellNestedWordProblem.Exchange.Mixed
variable {d : Nat} {sg : Fin d→Bool} {g : Grid d sg} {T G H X : Type} [Group G] [Fintype H] [Fintype X]

theorem normalize (e : T→G) (mark : T) (one : e mark=1) (r : Nat) (f : R g→X→G)
    (first : H→G) (cf : H→Fin d→G) (goal : H→G) (h : Law H) (p : R g→Law X)
    (fr : ∀j x,Radius e r (f j x)) (hr : ∀z,Radius e r (first z)) (cr : ∀z j,Radius e r (cf z j)) :
    ∃ (bs : R g→X) (Z : R g→X→G),
      (∀j∈list g,∃pre : List (R g),pre.Sublist (list g) ∧ ∀x,Z j x =
        conjugate (1*(pre.map (fun i => f i (bs i))).prod) (f j x*(f j (bs j))⁻¹)) ∧
      let V := values f Z bs first cf
      let n := scale g*r
      Bounded V e n ∧
      (h.avg (fun z => chance (WellNestedWordProblem.Exchange.IndependentField.pi p) (test f first cf goal z)))^(2^(list g).length) ≤
        chance (allLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p)) (Good (model V e mark n) e) := by
  classical
  obtain ⟨bs,base⟩ := fix (list g) (nodup g) covers p h (test f first cf goal)
  obtain ⟨Z,translated,compiled⟩ := WellNestedWordProblem.Exchange.IndexedChanges.changes_at (list g) (nodup g) f bs 1
  have bd := bounded e r f Z bs first cf fr hr cr translated
  refine ⟨bs,Z,translated,bd,base.trans ?_⟩
  simp only [allLaw,chance,avg_prod]
  apply avg_mono; intro z
  rw [WellNestedWordProblem.Exchange.RoleLaw.mean]
  apply avg_mono; intro cells; apply avg_mono; intro uv
  by_cases ok : ∀mask : R g→Bool,test f first cf goal z (fun j => if mask j then joint cells uv j else bs j)
  · have pass := successful e mark one (scale g*r) f Z bs first cf goal z cells uv bd compiled ok
    simp [ok,pass]
  · simp [ok]; split <;> norm_num

#print axioms normalize
end WellNestedWordProblem.Exchange.AllCornersMass
