import WellNestedWordProblem.CubicalGeometry.LinkOrbitCliques
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Short loops in orbit links can be treated by products of
transporters and vertex stabilizers. This formulation permits
infinite stabilizers with nontrivial intersection with the kernel.
Each edge of the lifted loop stays in its original kernel orbit. -/
namespace WellNestedWordProblem.CubicalGeometry.LinkProducts
variable {G Q V : Type} [Group G] [Group Q] [MulAction G V]

def partialProduct (u : Nat→G) : Nat→G
  | 0 => 1
  | n+1 => partialProduct u n*u n

def Preserves (π : G→*Q) (a : Nat→V) (r : Nat→G) (n : Nat) : Prop :=
  ∀h : Nat→G,(∀i,i<n → h i∈MulAction.stabilizer G (a (i+1))) →
    π (partialProduct (fun i => r i*h i) n)=1 →
    ∃z : Nat→G,(∀i,i<n → z i∈MulAction.stabilizer G (a (i+1)) ∧ π (z i)=π (h i)) ∧
      partialProduct (fun i => r i*z i) n=1

theorem prefixes (π : G→*Q) (n : Nat) (u v : Nat→G)
    (step : ∀i,i<n → π (u i)=(π (v i))⁻¹*π (v (i+1))) (k : Nat) (le : k≤n) :
    π (partialProduct u k)=(π (v 0))⁻¹*π (v k) := by
  induction k with
  | zero => simp [partialProduct]
  | succ k ih => rw [partialProduct,map_mul,ih (by omega),step k (by omega)]; simp [mul_assoc]

/-- For every index below n, (a i,b i) denotes an oriented edge
representative and v i gives its chosen translate. The two copies
of the first edge at indices 0 and n have the same initial vertex.
The output u describes a genuinely closed polygon lifting the same
oriented quotient edges. -/
theorem closed_lift (π : G→*Q) (a b : Nat→V) (r v : Nat→G) (n : Nat)
    (first : a n=a 0) (last : v n=v 0)
    (transporter : ∀i,i<n → r i • a (i+1)=b i)
    (join_ : ∀i,i<n → ∃g∈π.ker,g • (v (i+1) • a (i+1))=v i • b i)
    (lift_ : Preserves π a r n) :
    ∃u : Nat→G,u 0=v 0 ∧ u n • a n=u 0 • a 0 ∧
      (∀i,i<n → u i • b i=u (i+1) • a (i+1)) ∧
      ∀i,i<n → ∃g∈π.ker,u i • a i=g • (v i • a i) ∧ u i • b i=g • (v i • b i) := by
  classical
  have can (i : Nat) : ∃x : G,i<n → x • a (i+1)=b i ∧ π x=(π (v i))⁻¹*π (v (i+1)) := by
    by_cases small : i<n
    · obtain ⟨g,ker,eq⟩ := join_ i small
      refine ⟨(v i)⁻¹*g*v (i+1),fun _ => ⟨?_,?_⟩⟩
      · simp only [mul_smul,eq,inv_smul_smul]
      · simp [show π g=1 from ker]
    · exact ⟨1,fun h => (small h).elim⟩
  choose x lifts using can
  let h (i : Nat) := (r i)⁻¹*x i
  have mem (i) (small : i<n) : h i∈MulAction.stabilizer G (a (i+1)) := by
    apply MulAction.mem_stabilizer_iff.mpr
    simp [h,mul_smul,(lifts i small).1,←transporter i small]
  have code : (fun i => r i*h i)=x := by funext i; simp [h]
  obtain ⟨z,props,closed⟩ := lift_ h mem (by
    rw [code,prefixes π n x v (fun i hi => (lifts i hi).2) n le_rfl,last]
    simp)
  let y (i : Nat) := r i*z i
  let u (i : Nat) := v 0*partialProduct y i
  have liftcode (i) (small : i<n) : π (y i)=(π (v i))⁻¹*π (v (i+1)) := by
    change π (r i*z i)=_
    rw [map_mul,(props i small).2,←map_mul]
    exact (congrFun code i) ▸ (lifts i small).2
  have match_ (i) (le : i≤n) : π (u i)=π (v i) := by simp [u,prefixes π n y v liftcode i le]
  refine ⟨u,by simp [u,partialProduct],by simp [u,y,closed,partialProduct,first],?_,?_⟩
  · intro i small
    have step : y i • a (i+1)=b i := by
      simp only [y,mul_smul,MulAction.mem_stabilizer_iff.mp (props i small).1,transporter i small]
    change (v 0*partialProduct y i) • b i=(v 0*(partialProduct y i*y i)) • a (i+1)
    simp only [mul_smul,step]
  · intro i small
    exact ⟨u i*(v i)⁻¹,by simp [MonoidHom.mem_ker,match_ i small.le],by simp [mul_smul],by simp [mul_smul]⟩

#print axioms closed_lift
end WellNestedWordProblem.CubicalGeometry.LinkProducts
