import WellNestedWordProblem.CubicalGeometry.SquarePaths
import Mathlib.Tactic.Group

/-! In a graded cubical graph, a component of a square-convex
preimage separates any distinct charges read on its exposed
sides. The potential uses only the boundaries of the chosen
component and is constant along paths avoiding it. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {V A : Type} [Group A]

noncomputable section

variable (B : Graded V) (inside marked : V→Prop) (side : V→A)

def cutCharge (x y : V) : A :=
  open Classical in
  if marked x ∧ ¬inside y then side y
  else if marked y ∧ ¬inside x then (side x)⁻¹
  else 1

variable {inside marked side}

private theorem cut_charge_inverse (sub : ∀ v, marked v → inside v) (x y : V) :
    cutCharge inside marked side y x=(cutCharge inside marked side x y)⁻¹ := by
  classical
  by_cases first : marked x ∧ ¬inside y
  · have second : ¬(marked y ∧ ¬inside x) := fun h => first.2 (sub y h.1)
    simp [cutCharge,first,second]
  · by_cases second : marked y ∧ ¬inside x <;> simp [cutCharge,first,second]

private def cutChart (inside : V→Prop) (side : V→A) (x : V) : A :=
  open Classical in if inside x then 1 else side x

private theorem cut_charge_as_difference {x y : V}
    (here : inside x ↔ marked x) (there : inside y ↔ marked y)
    (along : ¬inside x → ¬inside y → side x=side y) :
    cutCharge inside marked side x y=(cutChart inside side x)⁻¹*cutChart inside side y := by
  classical
  by_cases hi : inside x <;> by_cases hj : inside y
  · simp [cutCharge,cutChart,hi,hj]
  · simp [cutCharge,cutChart,hi,hj,here.mp hi]
  · simp [cutCharge,cutChart,hi,hj,there.mp hj,mt here.mpr hi]
  · simp [cutCharge,cutChart,hi,hj,mt here.mpr hi,mt there.mpr hj,along hi hj]

theorem marked_cut_charge_closed
    (sub : ∀ v, marked v → inside v)
    (coherent : ∀ {x y}, B.edge x y → inside x → inside y → (marked x ↔ marked y))
    (agree : ∀ {x y}, B.edge x y → ¬inside x → ¬inside y → side x=side y)
    (diagonal : ∀ {a b c d}, B.edge a b → B.edge b d → B.edge a c → B.edge c d →
      b≠c → a≠d → (inside a → inside d → inside b ∧ inside c) ∧
        (inside b → inside c → inside a ∧ inside d)) :
    Closed B (cutCharge inside marked side) := by
  classical
  refine ⟨fun {_ _} _ => cut_charge_inverse sub _ _,?_⟩
  intro a b c d ab bd ac cd ne ne'
  have ⟨ad,bc⟩ := diagonal ab bd ac cd ne ne'
  have sameAB : inside a → inside b → (marked a ↔ marked b) := coherent ab
  have sameBD : inside b → inside d → (marked b ↔ marked d) := coherent bd
  have sameAC : inside a → inside c → (marked a ↔ marked c) := coherent ac
  have sameCD : inside c → inside d → (marked c ↔ marked d) := coherent cd
  have sameAD (A_ : inside a) (D_ : inside d) : marked a ↔ marked d :=
    (sameAB A_ (ad A_ D_).1).trans (sameBD (ad A_ D_).1 D_)
  have sameBC (B_ : inside b) (C_ : inside c) : marked b ↔ marked c :=
    (sameAB (bc B_ C_).1 B_).symm.trans (sameAC (bc B_ C_).1 C_)
  by_cases any : marked a ∨ marked b ∨ marked c ∨ marked d
  · have A_ : inside a ↔ marked a := ⟨fun h => by
      rcases any with ma|mb|mc|md
      · exact ma
      · exact (sameAB h (sub _ mb)).mpr mb
      · exact (sameAC h (sub _ mc)).mpr mc
      · exact (sameAD h (sub _ md)).mpr md,sub _⟩
    have B_ : inside b ↔ marked b := ⟨fun h => by
      rcases any with ma|mb|mc|md
      · exact (sameAB (sub _ ma) h).mp ma
      · exact mb
      · exact (sameBC h (sub _ mc)).mpr mc
      · exact (sameBD h (sub _ md)).mpr md,sub _⟩
    have C_ : inside c ↔ marked c := ⟨fun h => by
      rcases any with ma|mb|mc|md
      · exact (sameAC (sub _ ma) h).mp ma
      · exact (sameBC (sub _ mb) h).mp mb
      · exact mc
      · exact (sameCD h (sub _ md)).mpr md,sub _⟩
    have D_ : inside d ↔ marked d := ⟨fun h => by
      rcases any with ma|mb|mc|md
      · exact (sameAD (sub _ ma) h).mp ma
      · exact (sameBD (sub _ mb) h).mp mb
      · exact (sameCD (sub _ mc) h).mp mc
      · exact md,sub _⟩
    rw [cut_charge_as_difference A_ B_ (agree ab),cut_charge_as_difference B_ D_ (agree bd),
      cut_charge_as_difference A_ C_ (agree ac),cut_charge_as_difference C_ D_ (agree cd)]
    simp only [mul_assoc,mul_inv_cancel_left]
  · obtain ⟨ma,h₁⟩ := not_or.mp any
    obtain ⟨mb,h₂⟩ := not_or.mp h₁
    obtain ⟨mc,md⟩ := not_or.mp h₂
    simp [cutCharge,ma,mb,mc,md]

theorem cut_potential_avoiding (closed : Closed B (cutCharge inside marked side))
    {x y : V} (e : B.edge x y) (noX : ¬marked x) (noY : ¬marked y) :
    potential B (cutCharge inside marked side) x=potential B (cutCharge inside marked side) y := by
  simpa [cutCharge,noX,noY] using integrate B (cutCharge inside marked side) closed e

theorem cut_potential_read_exiting_edge (closed : Closed B (cutCharge inside marked side))
    {x y : V} (e : B.edge x y) (yes : marked x) (out : ¬inside y) :
    potential B (cutCharge inside marked side) y=
      potential B (cutCharge inside marked side) x*side y := by
  simpa [cutCharge,yes,out] using (integrate B (cutCharge inside marked side) closed e).symm

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.marked_cut_charge_closed
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.cut_potential_avoiding
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.cut_potential_read_exiting_edge
