import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.FaceLoopEquivalence

/-! The Artin reading determines the endpoint of any started path
in a local special model. Normalization gives this without assuming
that the vertex set is finite. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

variable {L V : Type} {E : L → L → Prop} (X : Local E V)

theorem reads_end_unique {x y z : V} {w : Word L} (p : Reads X x w y) (q : Reads X x w z) : y = z := by
  induction p generalizing z with
  | nil => cases q; rfl
  | @cons x u y d w edge tail ih =>
    cases q with
    | @cons _ v _ _ _ alt rest =>
      have same : u = v := by
        obtain ⟨a,s⟩ := d
        cases s
        · exact (X.injective_edges a).prev edge alt
        · exact (X.injective_edges a).next edge alt
      subst v
      exact ih rest

/-- Path normalization proves uniqueness on arbitrary local models,
including infinite convex developments and their square lifts. -/
theorem path_end_unique {x y z : V} {g : Artin E} (p : Path X x g y) (q : Path X x g z) : y = z := by
  obtain ⟨u,up,p'⟩ := spell X p
  obtain ⟨v,vq,q'⟩ := spell X q
  obtain ⟨w,read,short,from_p⟩ := shorten X p'
  exact reads_end_unique X from_p (any_shortest X q' short (read.trans (up.trans vq.symm)))

end WellNestedWordProblem.MalnormalSpecialQuotients.Development

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory

variable {L V : Type} {E : L → L → Prop} {X : Local E V}

theorem labelMap_injective_on_local (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) (o : Sheets X) :
    Function.Injective (labelMap o) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro p hp
  have old : word p = 1 := congrArg Subtype.val hp
  let T := Frames.transport (Foot o)
  obtain ⟨w,path,eval⟩ := track sy ir T p
  rw [old] at path
  have one : w = 1 := congrArg Prod.snd
    (Development.path_end_unique (SquarePaths.universal (cover X)) path (Path.nil _))
  have eq : (cornerValue T (Foot o))⁻¹*T.map p*cornerValue T (Foot o) = 1 :=
    eval.symm.trans (one ▸ map_one _)
  change (cornerValue T (Foot o))⁻¹*Frames.value (Foot o) p*cornerValue T (Foot o) = 1 at eq
  rw [Frames.value_loop] at eq
  let c := cornerValue T (Foot o)
  change p = 1
  calc
    p = c*(c⁻¹*p*c)*c⁻¹ := by group
    _ = 1 := by rw [show c⁻¹*p*c=1 from eq,mul_one,mul_inv_cancel]

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.path_end_unique
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.labelMap_injective_on_local
