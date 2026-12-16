import WNExchangeCommuting

/-! Finite-support concentration and the degree-two conjugacy collision. -/
namespace WellNestedWordProblem.Exchange.Atoms
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Commuting
variable {X Y H G : Type} [Fintype X] [Fintype Y] [Fintype H] [Group G]

noncomputable def chance (a : Law X) (E : X → Prop) : ℝ := by
  classical exact a.avg (fun x => if E x then 1 else 0)

noncomputable def mass (a : Law X) (f : X → G) (g : G) := chance a (fun x => f x = g)

theorem chance_mono (a : Law X) {E F : X → Prop} (sub : ∀ x, E x → F x) : chance a E ≤ chance a F := by
  classical
  apply avg_mono
  intro x
  by_cases he : E x
  · simp [he,sub x he]
  · simp [he]; split <;> norm_num

noncomputable def push (a : Law X) (f : X → Y) : Law Y := by
  classical
  refine ⟨fun z => ∑ i, if f i = z then a.atom i else 0,?_,?_⟩
  · intro z; exact Finset.sum_nonneg (fun i _ => by split <;> simp [a.nonneg])
  · rw [Finset.sum_comm]; simp [a.total]

theorem avg_push (a : Law X) (f : X → Y) (score : Y → ℝ) :
    (push a f).avg score = a.avg (fun x => score (f x)) := by
  classical
  unfold Law.avg mean push; simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]; simp

theorem atom_push (a : Law X) (f : X → Y) (y : Y) : (push a f).atom y = chance a (fun x => f x = y) := by
  classical
  simp [push,chance,Law.avg,mean,mul_ite]

theorem chance_prod (a : Law X) (b : Law Y) (P : X → Y → Prop) :
    chance (a.prod b) (fun p => P p.1 p.2) = a.avg (fun x => chance b (P x)) := by
  classical exact avg_prod a b (fun p => if P p.1 p.2 then 1 else 0)

theorem chance_bound (a : Law X) {f : X → ℝ} (δ : ℝ) (hf : ∀ x, f x ≤ δ) : a.avg f ≤ δ := by
  refine (avg_mono a hf).trans_eq ?_; simp [Law.avg,mean,←Finset.sum_mul,a.total]

/-- An independent product can absorb a fixed multiplier or an additional
independent factor without increasing the maximum atom. -/
theorem quotient_atom (a : Law X) (b : Law Y) (f : X → G) (h : Y → G) (δ : ℝ)
    (bound : ∀ g, mass b h g ≤ δ) (g : G) :
    mass (a.prod b) (fun p => (f p.1)⁻¹ * h p.2) g ≤ δ := by
  change chance (a.prod b) (fun p => (f p.1)⁻¹ * h p.2 = g) ≤ δ
  rw [chance_prod a b (fun x y => (f x)⁻¹ * h y = g)]
  apply chance_bound
  intro x
  simpa only [inv_mul_eq_iff_eq_mul,mass] using bound (f x*g)

private theorem collision_commutes {x y c : G} (collision : x*c*x⁻¹ = y*c*y⁻¹) :
    Commute (y⁻¹*x) c := by
  change y⁻¹*x*c = c*(y⁻¹*x)
  calc
    _ = y⁻¹*(x*c*x⁻¹)*x := by simp [mul_assoc]
    _ = _ := by rw [collision]; simp [mul_assoc]

/-- Two independent successes with the same target force a commutation
relation. The target and coefficient may share a common random sample. -/
theorem conjugacy_collision (q : Law H) (a : Law X) (f : X → G) (c y : H → G) :
    (q.avg (fun z => chance a (fun x => f x*c z*(f x)⁻¹ = y z)))^2 ≤
      (a.prod a).avg (fun p => chance q (fun z => Commute ((f p.1)⁻¹*f p.2) (c z))) := by
  classical
  let E (z : H) (x : X) := f x*c z*(f x)⁻¹ = y z
  let hit (z : H) (x : X) : ℝ := if E z x then 1 else 0
  have h := square q (fun z => a.avg (hit z)) (fun z => avg_pos a (fun x => by dsimp [hit]; split <;> norm_num))
  change q.avg (fun z => a.avg (hit z)) ^ 2 ≤ _
  refine h.trans ?_
  rw [show (a.prod a).avg (fun p => chance q (fun z => Commute ((f p.1)⁻¹*f p.2) (c z))) =
    q.avg (fun z => chance (a.prod a) (fun p => Commute ((f p.1)⁻¹*f p.2) (c z))) by
    exact mean_swap _ _ _]
  apply avg_mono
  intro z
  rw [independent_square]
  apply avg_mono
  intro p
  by_cases hx : E z p.1
  · by_cases hy : E z p.2
    · have cc : Commute ((f p.1)⁻¹*f p.2) (c z) := collision_commutes (hy.trans hx.symm)
      simp [hit,hx,hy,cc]
    · simp [hit,hx,hy]; split <;> norm_num
  · simp [hit,hx]; split <;> norm_num

variable {T : Type}

/-- Two arbitrary sampling spaces can give repeated group values. Pushing the
laws onto their common finite group support preserves their true atom bounds.
The spellings need only be given for points actually attained by the maps. -/
theorem commuting_samples_of_grid [Finite T] [Nonempty T] (e : T → G)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X]
      (a : Law X) (b : Law Y) (f : X → G) (g : Y → G)
      (mark : T) (d : Nat) (δ : ℝ), e mark = 1 →
      (∀ t, (t ∈ Set.range f ∪ Set.range g) →
        ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t ∧ value e n=t⁻¹) →
      0 ≤ δ → (∀ t, mass a f t ≤ δ) → (∀ t, mass b g t ≤ δ) →
      (a.avg (fun x => chance b (fun y => Commute (f x) (g y))))^power ≤
        (factor k D (cells*(1+2*d)) : ℝ)*δ := by
  classical
  obtain ⟨power,cells,k,D,hp,core⟩ := commuting_probability_of_grid e gridLaw
  refine ⟨power,cells,k,D,hp,?_⟩
  intro X Y ix iy nx a b f g mark d δ hm spell hδ af bg
  let S := (Finset.univ.image f) ∪ (Finset.univ.image g)
  let xf (x : X) : ↥S := ⟨f x,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let yg (y : Y) : ↥S := ⟨g y,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let _ : Nonempty ↥S := ⟨xf (Classical.choice nx)⟩
  have rep (t : ↥S) : ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t.val ∧ value e n=t.val⁻¹ := by
    apply spell
    rcases Finset.mem_union.mp t.property with hx | hy
    · obtain ⟨x,_,v⟩ := Finset.mem_image.mp hx; exact Or.inl ⟨x,v⟩
    · obtain ⟨y,_,v⟩ := Finset.mem_image.mp hy; exact Or.inr ⟨y,v⟩
  choose p n pl nl pv nv using rep
  have inj : Function.Injective (fun j => value e (p j)) := fun x y h => Subtype.ext (by simpa [pv] using h)
  have b1 (t : ↥S) : (push a xf).atom t ≤ δ := by
    rw [atom_push]
    simpa [chance,mass,xf,Subtype.ext_iff] using af t.val
  have b2 (t : ↥S) : (push b yg).atom t ≤ δ := by
    rw [atom_push]
    simpa [chance,mass,yg,Subtype.ext_iff] using bg t.val
  have h := core ↥S (push a xf) (push b yg) mark p n d δ hm pl nl inj (fun t => (nv t).trans (by rw [pv])) hδ b1 b2
  rw [avg_push] at h
  simp only [avg_push] at h
  simpa [commTest,chance,pv,xf,yg] using h

theorem commuting_samples [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X]
      (a : Law X) (b : Law Y) (f : X → G) (g : Y → G)
      (mark : T) (d : Nat) (δ : ℝ), e mark = 1 →
      (∀ t, (t ∈ Set.range f ∪ Set.range g) →
        ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t ∧ value e n=t⁻¹) →
      0 ≤ δ → (∀ t, mass a f t ≤ δ) → (∀ t, mass b g t ≤ δ) →
      (a.avg (fun x => chance b (fun y => Commute (f x) (g y))))^power ≤
        (factor k D (cells*(1+2*d)) : ℝ)*δ :=
  commuting_samples_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn)

/-- Opposite signs in a quadratic word; the coefficient and the maximizing
target may be correlated. The bound is uniform in the target function. -/
theorem quadratic_opposite_of_grid [Finite T] [Nonempty T] (e : T → G)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (X H : Type) [Fintype X] [Fintype H] [Nonempty X]
      (a : Law X) (q : Law H) (f : X → G) (c y : H → G)
      (mark : T) (d : Nat) (δ : ℝ), e mark = 1 →
      (∀ t, (t ∈ Set.range (fun p : X × X => (f p.1)⁻¹ * f p.2) ∪ Set.range c) →
        ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t ∧ value e n=t⁻¹) →
      0 ≤ δ → (∀ t, mass a f t ≤ δ) → (∀ t, mass q c t ≤ δ) →
      (q.avg (fun z => chance a (fun x => f x*c z*(f x)⁻¹ = y z)))^power ≤
        (factor k D (cells*(1+2*d)) : ℝ)*δ := by
  obtain ⟨p,cells,k,D,hp,main⟩ := commuting_samples_of_grid e gridLaw
  refine ⟨2*p,cells,k,D,Nat.mul_pos (by decide) hp,?_⟩
  intro X H ix ih nx a q f c y mark d δ hm spell hδ af cq
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (conjugacy_collision q a f c y) p).trans ?_
  exact main (X × X) H (a.prod a) q (fun s => (f s.1)⁻¹ * f s.2) c mark d δ hm spell hδ
    (quotient_atom a a f f δ af) cq

theorem quadratic_opposite [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (X H : Type) [Fintype X] [Fintype H] [Nonempty X]
      (a : Law X) (q : Law H) (f : X → G) (c y : H → G)
      (mark : T) (d : Nat) (δ : ℝ), e mark = 1 →
      (∀ t, (t ∈ Set.range (fun p : X × X => (f p.1)⁻¹ * f p.2) ∪ Set.range c) →
        ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t ∧ value e n=t⁻¹) →
      0 ≤ δ → (∀ t, mass a f t ≤ δ) → (∀ t, mass q c t ≤ δ) →
      (q.avg (fun z => chance a (fun x => f x*c z*(f x)⁻¹ = y z)))^power ≤
        (factor k D (cells*(1+2*d)) : ℝ)*δ :=
  quadratic_opposite_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn)

#print axioms quadratic_opposite
#print axioms commuting_samples
#print axioms avg_push
#print axioms quotient_atom
#print axioms conjugacy_collision
end WellNestedWordProblem.Exchange.Atoms
