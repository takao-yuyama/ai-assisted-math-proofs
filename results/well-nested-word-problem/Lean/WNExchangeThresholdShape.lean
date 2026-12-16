import WNExchangeThresholdBase

/-! One signed shape of degree d+1. The two thresholds K^E and K^(EP)
allow an invocation of the degree-d estimate on the auxiliary switches
followed by another on the actual reduced chain. -/
namespace WellNestedWordProblem.Exchange.ThresholdShape
open WellNestedWordProblem.Exchange.Factorization WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.ChainEncoding
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.ThresholdPower WellNestedWordProblem.Exchange.Commuting WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.ThresholdBase WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.RenderedSize
open WellNestedWordProblem.Exchange.PaddedModel WellNestedWordProblem.Exchange.BlockFamily WellNestedWordProblem.Exchange.DonorModel WellNestedWordProblem.Exchange.RoleLaw WellNestedWordProblem.Exchange.MiddleCoefficients
open WellNestedWordProblem.Exchange.AtNormalForm
variable {G T : Type} [Group G]

def Shape (e : T→G) {d : Nat} (sg : Fin d→Bool) (L P : Nat) :=
  ∀ K : ℝ,2≤K → ∀r : Nat,(r:ℝ)≤K → ∀ (H Y : Type) [Fintype H] [Fintype Y] [Nonempty Y] (h : Law H)
    (v : Y→G), Factors e L r ((K⁻¹)^P) Y v → ∀ (first : H→G) (cf : H→Fin d→G) (goal : H→G),
    (∀z,Radius e r (first z)) → (∀z j,Radius e r (cf z j)) →
    (∀c∈WellNestedWordProblem.Exchange.OriginalSwitches.original (originalSlots first cf sg),Atom h ((K⁻¹)^P) c.2) →
    h.avg (fun z => chance (uniform Y) (fun a => equation
      ((true,first z)::WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (cf z)) (v a)=goal z)) ≤ K⁻¹

theorem role_count {d : Nat} {sg : Fin d→Bool} (g : Grid d sg) : 0<(list g).length := by
  have mem := WellNestedWordProblem.Exchange.DonorModel.covers (Sum.inr (Sum.inl g.last.2) : R g)
  exact List.length_pos_of_mem mem

theorem from_reduction (e:T→G) (d L P:Nat) (hL:0<L) (hP:0<P)
    (ih:Holds e d L P) (sg:Fin d→Bool) (law:WellNestedWordProblem.Exchange.DegreeStep.LawOfReduction e d sg) :
    ∃l q:Nat,0<l ∧ 0<q ∧ Shape e sg l q := by
  obtain ⟨g,k,D,m,pwr,positive,step⟩ := law
  let t := (list g).length
  let w (r : Nat) := (L+1)*r
  let n (r : Nat) := WellNestedWordProblem.Exchange.DonorModel.scale g*w r
  let b₁ (r : Nat) := (2*t+2)*w r
  let b₂ (r : Nat) := WellNestedWordProblem.Exchange.DegreeStep.auxRadius g (w r)
  let b₃ (r : Nat) := WellNestedWordProblem.Exchange.FieldRadius.scale g*n r
  let b (r : Nat) := b₁ r+b₂ r+b₃ r
  have we : Envelope w := left (L+1) id_bound
  have ne : Envelope n := left _ we
  have aux : Envelope b₂ := left _ (plus (left (g.m+1) ne) (left (g.m+1) ne))
  obtain ⟨B,radiusBound⟩ := plus (plus (left (2*t+2) we) aux) (left (WellNestedWordProblem.Exchange.FieldRadius.scale g) ne)
  obtain ⟨A,factorBound⟩ := power (factor_bound k D (size_bound g we)) pwr
  let E := m+A+B+1
  let Q := (E*P)*P
  have he : 0<E := Nat.zero_lt_succ _
  have hq : 0<Q := Nat.mul_pos (Nat.mul_pos he hP) hP
  refine ⟨t*L,Q,Nat.mul_pos (role_count g) hL,hq,?_⟩
  intro K large r R H Y _ _ _ h v z first cf goal fr cr old
  let K₀ := K^E
  let K₁ := K^(E*P)
  let δ := (K⁻¹)^Q
  let η := (K₀⁻¹)^P
  have non : 1≤K := by linarith
  have K0 : 2≤K₀ := large.trans (by simpa only [pow_one] using pow_le_pow_right₀ non (show 1≤E from he))
  have size_order : E≤E*P := Nat.le_mul_of_pos_right _ hP
  have monotone : K₀≤K₁ := lift_scale large size_order
  have K1 := K0.trans monotone
  have δeq : δ=(K₁⁻¹)^P := by simp [δ,Q,K₁,pow_mul]
  have ηeq : η=K₁⁻¹ := by simp [η,K₀,K₁,pow_mul]
  have δle : δ≤η := by
    rw [δeq,ηeq]; simpa using inverse_bound K1 (P:=1) (Q:=P) hP
  have r0 : (b r : ℝ)≤K₀ := (radiusBound K large r R).trans (lift_scale large (by dsimp [E]; omega))
  have wge : r≤w r := by dsimp [w]; rw [Nat.add_mul]; omega
  let X := Fin L→z.domain
  let F : WellNestedWordProblem.Exchange.DonorModel.R g→X→G := WellNestedWordProblem.Exchange.BlockFamily.block g z
  let p (_ : WellNestedWordProblem.Exchange.DonorModel.R g) := uniform X
  have rep (i) := factored g z i
  have sizes (i) (x : X) : Radius e (w r) (F i x) :=
    (radius (rep i) x).mono (Nat.mul_le_mul_right r (Nat.le_succ L))
  let prob := h.avg (fun i => chance (WellNestedWordProblem.Exchange.IndependentField.pi p) (test F first cf goal i))
  have equal (i : H) : chance (uniform Y) (fun y => equation ((true,first i)::WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (cf i)) (v y)=goal i) =
      chance (WellNestedWordProblem.Exchange.IndependentField.pi p) (test F first cf goal i) := by
    rw [show WellNestedWordProblem.Exchange.IndependentField.pi p=uniform (WellNestedWordProblem.Exchange.DonorModel.R g→X) from uniform_pi]
    exact chance_equiv (coords g z) _ _ (fun y => by rw [joined g z y]; rfl)
  simp_rw [equal]
  change prob≤K⁻¹
  by_cases pos : 0<prob
  · obtain ⟨bs,Z,c,j,tr,C,tar,_,drop,sz,est,sw⟩ := step H X (w r) F first cf goal h p sizes
      (fun i => (fr i).mono wge) (fun i k => (cr i k).mono wge) pos
    have factors (i) : Nonempty (Factors e L (b r) δ X (Z i)) := by
      obtain ⟨f⟩ := donor g hL F bs Z rep (w r) wge sizes tr i
      exact ⟨weaken f (by dsimp [b,b₁,t]; omega) le_rfl⟩
    have oracles (i) : Oracle e h (p i) (Z i) d (b₂ r) δ η := by
      intro chain deg rad atoms
      obtain ⟨f⟩ := factors i
      rw [ηeq]
      exact ih K₁ K1 (b r) (r0.trans monotone) H X h (Z i) (δeq ▸ f) chain deg
        (all_mono rad (by dsimp [b]; omega)) (δeq ▸ atoms)
    let outside := WellNestedWordProblem.Exchange.StageReduction.law (WellNestedWordProblem.Exchange.GrammarStep.frozenLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p) c j)
      (columns p c) (WellNestedWordProblem.Exchange.RoleLaw.nodes p j)
    have switches := sw δ η δle old (oracles _) (oracles _)
    obtain ⟨f⟩ := factors (.inr (.inl c))
    have lower := ih K₀ K0 (b r) r0 _ X outside (Z (.inr (.inl c))) (weaken f le_rfl δle)
      C drop (all_mono sz (by dsimp [b,b₃,n]; omega)) switches tar
    have cost := factorBound K large r R
    have hmul := mul_le_mul (show (factor k D (lengthAt g (required g (n r))) : ℝ)^pwr≤K^A by exact_mod_cast cost)
      lower (avg_pos _ (fun _ => avg_pos _ (fun _ => by split <;> norm_num))) (pow_nonneg (by linarith) _)
    apply absorb large (t:=m) (b:=A) (P:=E) positive pos.le (inv_nonneg.mpr (by linarith : 0≤K₀))
      (by dsimp [E]; omega) (est.trans hmul)
    simp [K₀]
  · exact (le_of_not_gt pos).trans (inv_nonneg.mpr (by linarith))

theorem from_lower [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1})
    (d L P : Nat) (hd : 2≤d) (hL : 0<L) (hP : 0<P) (ih : Holds e d L P) (sg : Fin d→Bool) :
    ∃ l q : Nat,0<l ∧ 0<q ∧ Shape e sg l q :=
  from_reduction e d L P hL hP ih sg (WellNestedWordProblem.Exchange.DegreeStep.law_of_grammar e mark one wp d hd sg)

#print axioms from_lower
end WellNestedWordProblem.Exchange.ThresholdShape
