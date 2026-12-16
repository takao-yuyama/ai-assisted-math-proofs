import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalCover
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalDisplacements

/-! The signed displacement of a completion edge is realized by an
actual path in the original local isometry. The labels of closed
original paths form a subgroup of the right-angled Artin group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} {X:Local E V}

theorem Path.append {u v w:V} {a b:Artin E} (p:Path X u a v) (q:Path X v b w) : Path X u (a*b) w := by
  induction q with
  | nil => simpa using p
  | plus z _ edge ih => simpa only [mul_assoc] using ih.plus z edge
  | minus z _ edge ih => simpa only [mul_assoc] using ih.minus z edge

theorem Path.forward {u v:V} (z:L) (edge:X.edge z u v) : Path X u (gen E z) v := by
  simpa using (Path.nil u : Path X u 1 u).plus z edge

theorem Path.backward {u v:V} (z:L) (edge:X.edge z u v) : Path X v (gen E z)⁻¹ u := by
  simpa using (Path.nil v : Path X v 1 v).minus z edge

theorem Path.reverse {u v:V} {a:Artin E} (p:Path X u a v) : Path X v a⁻¹ u := by
  induction p with
  | nil => simpa using (Path.nil _)
  | plus z _ edge ih => simpa only [mul_inv_rev] using (Path.backward z edge).append ih
  | minus z _ edge ih => simpa only [mul_inv_rev,inv_inv] using (Path.forward z edge).append ih

def loops (X:Local E V) (o:V) : Subgroup (Artin E) where
  carrier:={g|Path X o g o}
  one_mem':=.nil o
  mul_mem':=fun p q=>p.append q
  inv_mem':=fun p=>p.reverse

theorem steps_path (z:L) {x y:V} {n:Nat} (p:Steps (X.edge z) x n y) : Path X x (gen E z^n) y := by
  induction p with
  | nil => simpa using (Path.nil x)
  | snoc _ e ih => simpa only [pow_succ] using ih.plus z e

theorem displacement_path [Finite V] (X:Local E V) (a:L) (x:V) :
    Path X x (gen E a^displacement (X.injective_edges a) x) (rotation (X.injective_edges a) x) := by
  classical
  let h:=X.injective_edges a
  by_cases yes:∃y,X.edge a x y
  · obtain ⟨y,e⟩:=yes
    have eq:=rotation_eq h (Or.inl e)
    simpa only [displacement,if_pos (show ∃y,X.edge a x y from ⟨y,e⟩),zpow_one,eq] using (Path.forward a e)
  · obtain old|⟨_,_,p⟩:=rotated h x
    · exact (yes ⟨_,old⟩).elim
    · have path:= (steps_path a (attained p)).reverse
      simpa only [displacement,if_neg yes,zpow_neg,zpow_natCast] using path

#print axioms displacement_path
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

