import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCoverWalls

/-! The finite covers of the augmented Salvetti model pull back the
actual peripheral immersions. A single finite quotient makes each
component of each peripheral immersion injective on vertices. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L V Q : Type} {E : L → L → Prop} [Group Q]
variable {X : Local E V} (π : Artin E →* Q)

/-- The pullback of a peripheral immersion to the finite label cover. -/
def coverPeripheral (P : Peripheral X) : Peripheral (finiteCover X π) where
  W := P.W × Q
  Y := finiteCover P.Y π
  vertex u := (P.vertex u.1,u.2)
  map_edge := by
    intro a u v e
    exact lift_edge X π a _ _ (P.map_edge a e.choose) (edge_value P.Y π a e)

theorem cover_path_from {x y : V} {g : Artin E} (p : Path X x g y) (q : Q) :
    Path (finiteCover X π) (x,q) g (y,q*π g) := by
  induction p with
  | nil =>
    simpa only [map_one,mul_one] using (Path.nil (X := finiteCover X π) (x,q))
  | plus a t step ih =>
    rw [map_mul,←mul_assoc]
    exact ih.plus a (lift_edge X π a _ _ step rfl)
  | minus a t step ih =>
    rw [map_mul,map_inv,←mul_assoc]
    exact ih.minus a (lift_edge X π a _ _ step (inv_mul_cancel_right ..).symm)

/-- The subgroup represented at any sheet is the original loop group
intersected with the covering kernel. -/
theorem cover_loops_at (x : V) (q : Q) :
    loops (finiteCover X π) (x,q) = loops X x ⊓ π.ker := by
  ext g
  constructor
  · intro h
    obtain ⟨p,value⟩ := transfer X π (show Path (finiteCover X π) (x,q) g (x,q) from h)
    exact ⟨p,(mul_left_cancel ((mul_one q).trans value)).symm⟩
  · rintro ⟨p,k⟩
    have closed := cover_path_from (X := X) π (show Path X x g x from p) q
    rwa [show π g = 1 from k,mul_one] at closed

/-- If the cover kills the completed path action of the peripheral
model, its lift is injective on vertices in each path component. -/
theorem coverPeripheral_injective_along_path (P : Peripheral X) [Finite P.W]
    (small : π.ker ≤ (actionHom P.Y).ker) {x y : (coverPeripheral π P).W} {g : Artin E}
    (p : Path (coverPeripheral π P).Y x g y)
    (same : (coverPeripheral π P).vertex x = (coverPeripheral π P).vertex y) : x = y := by
  obtain ⟨old,value⟩ := transfer P.Y π p
  have second : x.2 = y.2 := congrArg (fun v : V × Q => v.2) same
  have ker : π g = 1 := (mul_left_cancel ((mul_one x.2).trans (second.trans value))).symm
  have read : actionHom P.Y g = 1 := small ker
  apply Prod.ext _ second
  simpa only [read,Equiv.Perm.one_apply] using (path_action P.Y old).symm

variable {I : Type} [Finite I] (P : I → Peripheral X) [∀ i, Finite (P i).W]

/-- One finite normal label cover embeds every elevated peripheral
component, including all the basepoint choices. -/
theorem common_peripheral_cover :
    ∃ N : FiniteIndexNormalSubgroup (Artin E),
      let π := QuotientGroup.mk' N.toSubgroup
      ∀ (i : I) (x y : (coverPeripheral π (P i)).W) (g : Artin E),
        Path (coverPeripheral π (P i)).Y x g y →
        (coverPeripheral π (P i)).vertex x = (coverPeripheral π (P i)).vertex y → x = y := by
  let K (i : I) := (actionHom (P i).Y).ker
  let B := ⨅ i,K i
  let _ : B.Normal := Subgroup.normal_iInf_normal (fun i => inferInstanceAs (K i).Normal)
  let _ : B.FiniteIndex := Subgroup.finiteIndex_iInf (fun i => inferInstanceAs (K i).FiniteIndex)
  let N := FiniteIndexNormalSubgroup.ofSubgroup B
  refine ⟨N,fun i x y g path same => coverPeripheral_injective_along_path _ (P i) ?_ path same⟩
  exact fun k hk => Subgroup.mem_iInf.mp ((QuotientGroup.eq_one_iff k).mp hk) i

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.cover_loops_at
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.common_peripheral_cover
