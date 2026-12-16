import WellNestedWordProblem.MalnormalSpecialQuotients.TreeSheetGluing
import WellNestedWordProblem.MalnormalSpecialQuotients.SaturatedDoubleCosetSeparation

/-! A partial matching at one edge can follow selected states
along tree paths. If every element of a subgroup returns the
same observed state and the prescribed element returns a
distinct state, the full sheet action separates it from the
subgroup in a finite quotient. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph WellNestedWordProblem.CubicalGeometry.SquarePaths
set_option maxHeartbeats 3400000
noncomputable section

variable {G V U Z : Type} [Group G] [MulAction G V] [MulAction G Z] {X : SimpleGraph V}

theorem tree_observation_representation (tree : X.IsTree)
    (moves : ∀ g : G,∀ {v w},X.Adj v w→X.Adj (g • v) (g • w)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ v w,X.Adj v w→Cross G a b v w)
    (act : G→V→Equiv.Perm U) (identity : ∀ v,act 1 v=1)
    (product : ∀ g h x,act (g*h) x=act g (h • x)*act h x)
    (join : Equiv.Perm U) (compatible : ∀ (g : G), g • a = a → g • b = b → join * act g b = act g a * join)
    (visible : V→Z→Prop) (observed : V→Z→U)
    (invariant : ∀ (g : G) v z,visible (g • v) (g • z) ↔ visible v z)
    (natural : ∀ (g : G) v z,visible v z → observed (g • v) (g • z)=act g v (observed v z))
    (seam : ∀ z,visible a z→visible b z→join (observed b z)=observed a z) :
    ∃ (ρ : G→*Equiv.Perm U) (obs : Z→U),
      (∀ c d,obs c=obs d ↔ observed a c=observed a d) ∧
      ∀ (g : G) (c : Z) (p : X.Walk a (g • a)),visible a c →
        (∀ x∈p.support,visible x (g • c)) → ρ g (obs c)=obs (g • c) := by
  obtain ⟨S,acts,edge_chart⟩ := sheet_data_of_one_edge_orbit tree moves safe edge one act identity product join compatible
  let B := treeGrading tree a
  let q := potential B S.edge
  have root (x : V) (zero : B.level x=0) : x=a :=
    ((tree.connected a x).dist_eq_zero_iff.mp zero).symm
  obtain ⟨ρ,readρ⟩ := sheet_representation B a root (fun g _ _ e=>moves g e) S
  have direct (g : G) (z : Z) (atA : visible (g • a) z) (atB : visible (g • b) z) :
      S.edge (g • a) (g • b) (observed (g • b) z)=observed (g • a) z := by
    let c := g⁻¹ • z
    have ac : visible a c := (invariant g a c).mp (by rwa [smul_inv_smul])
    have bc : visible b c := (invariant g b c).mp (by rwa [smul_inv_smul])
    have readA := natural g a c ac
    have readB := natural g b c bc
    rw [smul_inv_smul] at readA readB
    rw [edge_chart g,readA,readB]
    simp only [Equiv.Perm.mul_apply]
    change act g a (join ((act g b).symm (act g b (observed b c))))=act g a (observed a c)
    rw [Equiv.symm_apply_apply,seam c ac bc]
  have along {x y : V} (e : X.Adj x y) (z : Z) (atX : visible x z) (atY : visible y z) :
      S.edge x y (observed y z)=observed x z := by
    obtain ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := one x y e
    · exact direct g z atX atY
    · have back : S.edge (g • b) (g • a)=(S.edge (g • a) (g • b))⁻¹ :=
        S.closed.inverse (moves g edge)
      rw [back,←direct g z atY atX]
      exact (S.edge (g • a) (g • b)).symm_apply_apply _
  have observed_along {x y : V} (p : X.Walk x y) (z : Z) (known : ∀ v∈p.support,visible v z) :
      q x (observed x z)=q y (observed y z) := by
    induction p with
    | nil => rfl
    | @cons x y v edge p ih =>
      have remains : ∀ w∈p.support,visible w z := fun w hw=>known w (List.mem_cons_of_mem _ hw)
      have first := known x (by simp)
      have second := remains y (by simp)
      have move := integrate B S.edge S.closed edge
      change q x*S.edge x y=q y at move
      calc
        q x (observed x z)=q x (S.edge x y (observed y z)) := congrArg (q x) (along edge z first second).symm
        _=q y (observed y z) := congrArg (fun e : Equiv.Perm U=>e (observed y z)) move
        _=q v (observed v z) := ih remains
  refine ⟨ρ,fun z=>q a (observed a z),fun _ _=>(q a).injective.eq_iff,?_⟩
  intro g c p known alongP
  have read := readρ g a
  change ρ g=q (g • a)*S.act g a*(q a)⁻¹ at read
  rw [read,acts]
  simp only [Equiv.Perm.mul_apply]
  change q (g • a) (act g a ((q a).symm (q a (observed a c))))=_
  rw [Equiv.symm_apply_apply,←natural g a c known]
  exact (observed_along p (g • c) alongP).symm

theorem separates_subgroup_by_tree_observations [Finite U]
    (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {v w}, X.Adj v w → X.Adj (g • v) (g • w)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ v w, X.Adj v w → Cross G a b v w)
    (act : G → V → Equiv.Perm U) (identity : ∀ v, act 1 v = 1)
    (product : ∀ g h x, act (g * h) x = act g (h • x) * act h x)
    (join : Equiv.Perm U) (compatible : ∀ (g : G), g • a = a → g • b = b → join * act g b = act g a * join)
    (visible : V → Z → Prop) (observed : V → Z → U)
    (invariant : ∀ (g : G) v z, visible (g • v) (g • z) ↔ visible v z)
    (natural : ∀ (g : G) v z, visible v z → observed (g • v) (g • z) = act g v (observed v z))
    (seam : ∀ z, visible a z → visible b z → join (observed b z) = observed a z)
    (K : Subgroup G) (g : G) (c : Z) (known : visible a c)
    (lifted : ∀ h ∈ K, ∃ p : X.Walk a (h • a), ∀ x ∈ p.support, visible x (h • c))
    (path : X.Walk a (g • a)) (visiblePath : ∀ x ∈ path.support, visible x (g • c))
    (different : ∀ h ∈ K, observed a (g • c) ≠ observed a (h • c)) :
    ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (K : Set G) g := by
  obtain ⟨ρ,obs,eq,read⟩ :=
    tree_observation_representation tree moves safe edge one act identity product join compatible
      visible observed invariant natural seam
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker,?_⟩
  intro h hh same
  obtain ⟨p,vis⟩ := lifted h hh
  have q : ρ g = ρ h := by
    change ρ (g⁻¹ * h) = 1 at same
    rw [map_mul,map_inv,inv_mul_eq_one] at same
    exact same
  apply different h hh
  apply (eq _ _).mp
  rw [←read g c path known visiblePath,←read h c p known vis,q]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.tree_observation_representation
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.separates_subgroup_by_tree_observations
