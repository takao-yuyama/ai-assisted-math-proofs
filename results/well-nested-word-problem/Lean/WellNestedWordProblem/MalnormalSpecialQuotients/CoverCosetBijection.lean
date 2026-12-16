import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosets
import WellNestedWordProblem.CubicalGeometry.TaggedCosets

/-! Peripheral cosets of the induced family in a normal cover are
in equivariant bijection with the original peripheral cosets. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

open WellNestedWordProblem.CubicalGeometry.Depth
noncomputable section

variable {G I : Type} [Group G] (B : Subgroup G) [B.Normal] (P : I → Subgroup G)

def inducedPeripheral (i : Label B P) : Subgroup B := peripheral B P i.1 i.2.out

/-- A coset based at a chosen double-coset representative, read
back as an original peripheral coset. -/
def originalCoset (c : Coset (inducedPeripheral B P)) : Coset P := by
  rcases c with ⟨⟨i,j⟩,q⟩
  refine ⟨i,Quotient.liftOn q (fun b : B => QuotientGroup.mk (b.val*j.out.out⁻¹)) ?_⟩
  intro x y same
  have contained : x⁻¹*y ∈ inducedPeripheral B P ⟨i,j⟩ :=
    QuotientGroup.eq.mp (Quotient.sound same)
  have conjugated := (mem_peripheral B P i j.out _).mp contained
  apply QuotientGroup.eq.mpr
  have eq : (x.val*j.out.out⁻¹)⁻¹*(y.val*j.out.out⁻¹) =
      j.out.out*(x.val⁻¹*y.val)*j.out.out⁻¹ := by group
  exact eq.symm ▸ conjugated

theorem original_coset_representative (i : Label B P) (b : B) :
    originalCoset B P (representative (inducedPeripheral B P) i b) =
      representative P i.1 (b.val*i.2.out.out⁻¹) := by
  rcases i with ⟨i,j⟩
  rfl

theorem original_coset_moves (g : B) (c : Coset (inducedPeripheral B P)) :
    originalCoset B P (g • c) = g.val • originalCoset B P c := by
  rcases c with ⟨⟨i,j⟩,b⟩
  induction b using Quotient.ind with
  | _ b =>
    change representative P i ((g.val*b.val)*j.out.out⁻¹) =
      representative P i (g.val*(b.val*j.out.out⁻¹))
    rw [mul_assoc]

theorem original_coset_bijective : Function.Bijective (originalCoset B P) := by
  constructor
  · rintro ⟨⟨i,j⟩,x⟩ ⟨⟨k,l⟩,y⟩ equal
    have label : i = k := congrArg Coset.label equal
    subst k
    induction x using Quotient.ind with
    | _ x =>
      induction y using Quotient.ind with
      | _ y =>
        let q := j.out.out
        let r := l.out.out
        let g := q*(x.val⁻¹*y.val)*r⁻¹
        have cosets : (QuotientGroup.mk (x.val*q⁻¹) : G ⧸ P i) = QuotientGroup.mk (y.val*r⁻¹) :=
          coset_mk_inj P i equal
        have in_q : g ∈ P i := by
          have inside := QuotientGroup.eq.mp cosets
          have eq : g = (x.val*q⁻¹)⁻¹*(y.val*r⁻¹) := by dsimp [g]; group
          exact eq.symm ▸ inside
        let h : P i := ⟨g,in_q⟩
        have moved : h • l.out = j.out := by
          have read : g*r = q*(x⁻¹*y).val := by
            change q*(x.val⁻¹*y.val)*r⁻¹*r = _
            rw [inv_mul_cancel_right]
            rfl
          calc
            h • l.out = (QuotientGroup.mk (g*r) : G ⧸ B) := by
              rw [←QuotientGroup.out_eq' l.out (s := B)]
              rfl
            _ = QuotientGroup.mk (q*(x⁻¹*y).val) := congrArg QuotientGroup.mk read
            _ = QuotientGroup.mk q := QuotientGroup.mk_mul_of_mem _ (x⁻¹*y).property
            _ = j.out := QuotientGroup.out_eq' j.out
        have same : j = l :=
          (Quotient.out_eq j).symm.trans ((Quotient.sound ⟨h,moved⟩ : Quotient.mk _ j.out =
            (Quotient.mk _ l.out : Classes B P i)).trans (Quotient.out_eq l))
        subst l
        let s : Label B P := ⟨i,j⟩
        have same_local : (QuotientGroup.mk x : B ⧸ inducedPeripheral B P s) = QuotientGroup.mk y := by
          apply QuotientGroup.eq.mpr
          apply (mem_peripheral B P i j.out _).mpr
          simpa only [Subgroup.coe_mul,Subgroup.coe_inv] using in_q
        exact congrArg (Coset.mk s) same_local
  · rintro ⟨i,x⟩
    induction x using Quotient.ind with
    | _ x =>
      let q : G ⧸ B := QuotientGroup.mk x⁻¹
      obtain ⟨j,y,b,read⟩ := represents B P i q
      obtain ⟨c,coord⟩ := QuotientGroup.mk_out_eq_mul (s := B) x⁻¹
      have same : q.out = x⁻¹*c.val := coord
      have start : x = (c*b⁻¹).val*j.out.out⁻¹*y.val⁻¹ := by
        have eq : x⁻¹*c.val = y.val*j.out.out*b.val := same.symm.trans read
        have steps := congrArg (fun v : G => c.val*v⁻¹) eq
        simpa only [mul_inv_rev,inv_inv,←mul_assoc,Subgroup.coe_mul,Subgroup.coe_inv,
          mul_inv_cancel,one_mul] using steps
      refine ⟨representative (inducedPeripheral B P) ⟨i,j⟩ (c*b⁻¹),?_⟩
      rw [original_coset_representative]
      apply congrArg (Coset.mk i)
      change (QuotientGroup.mk ((c*b⁻¹).val*j.out.out⁻¹) : G ⧸ P i) = QuotientGroup.mk x
      rw [start,QuotientGroup.mk_mul_of_mem _ ((P i).inv_mem y.property)]


/-- The stabilizer after restriction to the cover is the
intersection with the covering subgroup. -/
theorem original_coset_stabilizer (c : Coset (inducedPeripheral B P)) :
    MulAction.stabilizer B c =
      (MulAction.stabilizer G (originalCoset B P c)).comap B.subtype := by
  ext g
  change g • c = c ↔ g.val • originalCoset B P c = originalCoset B P c
  rw [←original_coset_moves]
  exact ⟨fun h => congrArg (originalCoset B P) h, fun h => (original_coset_bijective B P).injective h⟩

/-- Almost malnormal separation of original cosets is inherited
by the stabilizers of the actual elevations. -/
theorem induced_cosets_separated
    (h : ∀ u v : Coset P, Infinite (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v :
      Subgroup G) → u = v)
    (u v : Coset (inducedPeripheral B P))
    (inf : Infinite (MulAction.stabilizer B u ⊓ MulAction.stabilizer B v : Subgroup B)) :
    u = v := by
  apply (original_coset_bijective B P).injective
  apply h
  let f : (MulAction.stabilizer B u ⊓ MulAction.stabilizer B v : Subgroup B) →
      (MulAction.stabilizer G (originalCoset B P u) ⊓
        MulAction.stabilizer G (originalCoset B P v) : Subgroup G) :=
    fun g => ⟨g.val.val,⟨(original_coset_stabilizer B P u).le g.property.1,
      (original_coset_stabilizer B P v).le g.property.2⟩⟩
  refine Infinite.of_injective f (fun a b eq => ?_)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : (MulAction.stabilizer G (originalCoset B P u) ⊓
    MulAction.stabilizer G (originalCoset B P v) : Subgroup G) => z.val) eq

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.original_coset_bijective
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.original_coset_stabilizer
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.induced_cosets_separated
