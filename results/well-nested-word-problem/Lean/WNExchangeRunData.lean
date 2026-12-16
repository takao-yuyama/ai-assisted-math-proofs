import WNExchangeMiddleCoefficients
import WNExchangeAtNormalForm

/-! An actual cut supplies every smaller gap's radius, degree, old switch
atoms, and the original coefficient in the exceptional central case. -/
namespace WellNestedWordProblem.Exchange.RunData
open WellNestedWordProblem.Exchange.AuxiliaryChain WellNestedWordProblem.Exchange.OriginalSwitches WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.SliceProbability
open WellNestedWordProblem.Exchange.MiddleCoefficients WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.Box
variable {G T H : Type} [Group G] [Fintype H] {e : T→G}

structure Part (e : T→G) (h : Law H) (d n : Nat) (δ : ℝ) (xs : List (Letter (H→G))) : Prop where
  length_le : xs.length≤d
  radius : ∀z∈xs,Uniform e n z.1
  atom : ∀z∈deltas xs,Atom h δ z.2

structure Gap (e : T→G) (h : Law H) (d n : Nat) (δ : ℝ) (a b : Pick (H→G)) : Prop where
  part : Part e h d n δ a.2
  adjacent : a.2=[] → a.1.2≠b.1.2 → Atom h δ (a.1.1⁻¹*b.1.1)

structure Initial (e : T→G) (h : Law H) (d n : Nat) (δ : ℝ) (pre : List (Letter (H→G))) (p : Pick (H→G)) : Prop where
  part : Part e h d n δ (initialSlots pre p.1.1 p.1.2)
  exception : pre=[] → p.1.2=false → Atom h δ p.1.1
  head : Uniform e n p.1.1

theorem slice {h : Law H} {d n : Nat} {δ : ℝ} {full xs : List (Letter (H→G))} {P Q : List (Letter (H→G))}
    (len : full.length≤d) (sz : ∀z∈full,Uniform e n z.1) (small : ∀z∈deltas ((1,true)::full),Atom h δ z.2)
    (shape : full=P++xs++Q) : Part e h d n δ xs := by
  subst full
  refine ⟨by simp only [List.length_append] at len; omega,fun z hz => sz z (by simp [hz]),?_⟩
  intro z hz
  apply small z
  simpa using in_slice ((1,true)::P) xs Q z hz

theorem cut {h : Law H} {d n : Nat} {δ : ℝ} (pre : List (Letter (H→G))) (p : Pick (H→G)) (ps : List (Pick (H→G)))
    (full : List (Letter (H→G))) (shape : letters (flatten ⟨pre,p::ps⟩)=full) (len : full.length≤d)
    (sz : ∀z∈full,Uniform e n z.1) (small : ∀z∈deltas ((1,true)::full),Atom h δ z.2) :
    Initial e h d n δ pre p ∧ ∀a b L R,p::ps=L++a::b::R → Gap e h d n δ a b := by
  obtain ⟨⟨tail,front⟩,ranges⟩ := runs_cover pre p ps
  rw [shape] at front ranges
  constructor
  · have hshape : ∃ rest,full=initialSlots pre p.1.1 p.1.2++rest := by
      obtain ⟨⟨c,b⟩,mid⟩ := p
      cases b <;> simp [initialSlots,front,List.append_assoc]
    obtain ⟨rest,form⟩ := hshape
    refine ⟨slice len sz small (P:=[]) (by simpa using form),?_,sz p.1 (by simp [front])⟩
    intro un minus
    have pair : (true,(1 : H→G)⁻¹*p.1.1) ∈ deltas ((1,true)::full) := by
      apply (delta_pair _ _).mpr
      refine ⟨(1,true),p.1,[],tail,?_,by simp [minus],rfl⟩
      simp [front,un]
    simpa using small _ pair
  · intro a b L R chain
    obtain ⟨l,r,range⟩ := ranges a b L R chain
    have inside : full=(l++[a.1])++a.2++([b.1]++r) := by simpa [List.append_assoc] using range
    refine ⟨slice len sz small inside,?_⟩
    intro eq diff
    have pair : (a.1.2,a.1.1⁻¹*b.1.1)∈deltas ((1,true)::full) := by
      apply (delta_pair _ _).mpr
      exact ⟨a.1,b.1,(1,true)::l,r,by simp [range,eq],diff,rfl⟩
    exact small _ pair

#print axioms cut
end WellNestedWordProblem.Exchange.RunData
