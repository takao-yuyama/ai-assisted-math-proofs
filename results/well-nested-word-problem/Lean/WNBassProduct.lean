import WNBassGeneration

/-! A group action without inversions and with trivial edge stabilizers
has the free product decomposition with one vertex stabilizer per orbit
and one infinite cyclic factor per edge outside the quotient spanning tree. -/
namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
open WNPlane.FreeFactors (Fix)
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

abbrev Extra := {q:EdgeClass a // ¬Internal d q}
abbrev Index := Orbit a⊕Extra d

abbrev Factor : Index d→Type
  | .inl v => Fix a (d.point v)
  | .inr _ => Multiplicative ℤ

instance instGroupFactor (i:Index d) : Group (Factor d i) := by cases i <;> dsimp [Factor] <;> infer_instance

abbrev Formal := Monoid.CoprodI (Factor d)
def vertexPart (v:Orbit a) : Fix a (d.point v)→*Formal d := Monoid.CoprodI.of (M:=Factor d) (i:=Sum.inl v)
def edgePart (u:Extra d) : Multiplicative ℤ→*Formal d := Monoid.CoprodI.of (M:=Factor d) (i:=Sum.inr u)
noncomputable def stablePart (q:EdgeClass a) : Formal d := by
  classical exact if h:Internal d q then 1 else edgePart d ⟨q,h⟩ (Multiplicative.ofAdd (1:ℤ))

private theorem stable_internal (q:EdgeClass a) (h:Internal d q) : stablePart d q=1 := by simp [stablePart,h]

noncomputable def into (no:NoInversion a) (free:EdgeFree a) : G→*Formal d :=
  develop (labels (vertexPart d) (stablePart d) no free)

noncomputable def factors : ∀i:Index d,Factor d i→*G
  | .inl v => (Fix a (d.point v)).subtype
  | .inr q => zpowersHom G (generator d q.val)

noncomputable def evaluate : Formal d→*G := Monoid.CoprodI.lift (factors d)

theorem evaluates_vertex (v:Orbit a) (x:Fix a (d.point v)) : evaluate d (vertexPart d v x)=x := by exact Monoid.CoprodI.lift_of (factors d) (i:=Sum.inl v) x
theorem evaluates_edge (q:Extra d) (x:Multiplicative ℤ) : evaluate d (edgePart d q x)=(generator d q.val)^x.toAdd := by
  exact Monoid.CoprodI.lift_of (factors d) (i:=Sum.inr q) x

theorem inverse_left (no:NoInversion a) (free:EdgeFree a) : (into d no free).comp (evaluate d)=MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i with
  | inl v =>
    apply MonoidHom.ext
    intro x
    change into d no free (evaluate d (vertexPart d v x))=vertexPart d v x
    rw [evaluates_vertex d v x]
    exact image_fix no free _ _ (stable_internal d) v x
  | inr u =>
    apply MonoidHom.ext
    intro x
    change into d no free (evaluate d (edgePart d u x))=edgePart d u x
    rw [evaluates_edge d u x,map_zpow]
    have gen : into d no free (generator d u.val)=stablePart d u.val := image_generator no free _ _ (stable_internal d) _
    rw [gen,stablePart,dif_neg u.property]
    exact (MonoidHom.apply_mint (Formal d) (edgePart d u) x).symm

theorem inverse_right (no:NoInversion a) (free:EdgeFree a) : (evaluate d).comp (into d no free)=MonoidHom.id _ := by
  apply ext_maps d
  · intro q x
    change evaluate d (into d no free x)=x
    rw [show into d no free x=vertexPart d q x from image_fix no free _ _ (stable_internal d) q x,evaluates_vertex]
  · intro q h
    change evaluate d (into d no free (generator d q))=generator d q
    rw [show into d no free (generator d q)=stablePart d q from image_generator no free _ _ (stable_internal d) _,stablePart,dif_neg h,evaluates_edge]
    exact zpow_one _

noncomputable def decomposition (no:NoInversion a) (free:EdgeFree a) : Formal d≃*G where
  toFun := evaluate d
  invFun := into d no free
  left_inv x := DFunLike.congr_fun (inverse_left d no free) x
  right_inv x := DFunLike.congr_fun (inverse_right d no free) x
  map_mul' := (evaluate d).map_mul

#print axioms decomposition
end WellNestedWordProblem.BassSerre
