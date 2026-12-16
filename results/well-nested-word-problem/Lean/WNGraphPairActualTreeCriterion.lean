import WNGraphPairRelativeTreeMarkings
import WNGraphPairFiniteTreeStars
import WNGraphPairStarOrbitData

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WNPlane.FreeFactors Function
attribute [local instance] WNPlane.projectInstance
variable {G V : Type} [Group G] {t : Rooted V} (a : Action G V t)
variable (P:V→Type) [∀v,MulAction (Fix a v) (P v)] (p : ∀ v, P v → G)

@[instance_reducible] noncomputable def localAction (v:V):MulAction (Fix a v) (VertexStar t P v):=by
  let _:=flagAction a v
  exact inferInstanceAs (MulAction (Fix a v) ({e:Upper t // incident t e v}⊕P v))

def LocalIrreducible (v:V):Prop:=
  let _:=localAction a P v
  (IsCyclic (Fix a v) ∧ Nontrivial (VertexStar t P v)) ∨
    (∃(E:Type) (_:Fintype E) (_:Nontrivial E),Nonempty (Fix a v≃*FreeGroup E)) ∧
      IndecomposableFlags (Fix a v) (id:VertexStar t P v→VertexStar t P v)

theorem local_stabilizer (z : Upper t → G) (no:NoInversion a)
    (edge:∀e,Fix a e.val ⊓ Fix a (t.parent e.val)=Subgroup.zpowers (z e))
    (extra:∀v (u:P v),(MulAction.stabilizer (Fix a v) u).map (Fix a v).subtype=Subgroup.zpowers (p v u))
    (v:V) (d:VertexStar t P v):
    let _:=localAction a P v
    (MulAction.stabilizer (Fix a v) d).map (Fix a v).subtype=Subgroup.zpowers (Sum.elim (fun e => z e.val) (p v) d):=by
  let _:=flagAction a v
  let _:=edgeAction a
  cases d with
  | inl e=>
    have eq:MulAction.stabilizer (Fix a v) (Sum.inl e:{e:Upper t // incident t e v}⊕P v)=MulAction.stabilizer (Fix a v) e:=by
      ext h;change Sum.inl (h•e)=Sum.inl e ↔ h•e=e;exact ⟨Sum.inl.inj,congrArg Sum.inl⟩
    change (MulAction.stabilizer (Fix a v) (Sum.inl e:{e:Upper t // incident t e v}⊕P v)).map _=_
    rw [eq,flag_stabilizer a no v e]
    change MulAction.stabilizer G e.val=Subgroup.zpowers (z e.val)
    rw [←edge]
    ext g
    exact move_fixed a no e.val g
  | inr u=>
    have eq:MulAction.stabilizer (Fix a v) (Sum.inr u:{e:Upper t // incident t e v}⊕P v)=MulAction.stabilizer (Fix a v) u:=by
      ext h;change Sum.inr (h•u)=Sum.inr u ↔ h•u=u;exact ⟨Sum.inr.inj,congrArg Sum.inr⟩
    change (MulAction.stabilizer (Fix a v) (Sum.inr u:{e:Upper t // incident t e v}⊕P v)).map _=_
    rw [eq];exact extra v u

/-- The relative free-splitting criterion in any chosen finite free basis
of the acting group. The local data refer to the original tree action. -/
theorem actual_tree_indecomposable_of_basis {B : Type} [Finite B] (basis : G ≃* FreeGroup B)
    (z : Upper t → G) (no : NoInversion a) (finite : FiniteEdgeOrbits a) (e₀ : Upper t)
    (edge : ∀ e, Fix a e.val ⊓ Fix a (t.parent e.val) = Subgroup.zpowers (z e))
    (infinite : ∀ e, ¬ IsOfFinOrder (z e))
    (extra : ∀ v (u : P v), (MulAction.stabilizer (Fix a v) u).map (Fix a v).subtype =
      Subgroup.zpowers (p v u))
    (live : ∀ v u, ¬ IsOfFinOrder (p v u)) (finiteP : ∀ v, Finite (MulAction.orbitRel.Quotient (Fix a v) (P v)))
    (non : ∀ v, Nonempty (VertexStar t P v)) (local_ : ∀ v, LocalIrreducible a P v)
    {L R : Type} [Group L] [Group R] [Nontrivial L] [Nontrivial R] (e : G ≃* Monoid.Coprod L R) :
    ¬ ∀ v u, ∃ k : Monoid.Coprod L R, k⁻¹ * e (p v u) * k ∈ Monoid.Coprod.inl.range ∨
      k⁻¹ * e (p v u) * k ∈ Monoid.Coprod.inr.range := by
  classical
  let _ := edgeAction a
  let _ := MulAction.compHom (Upper t) basis.symm.toMonoidHom
  let z' (d : Upper t) := basis (z d)
  let p' (v : V) (u : P v) := basis (p v u)
  have st (d : Upper t) : MulAction.stabilizer G d = Subgroup.zpowers (z d) := by
    rw [← edge]
    ext x
    exact move_fixed a no d x
  have inf' {x : G} (h : ¬ IsOfFinOrder x) : ¬ IsOfFinOrder (basis x) :=
    fun fin => h ((show Injective basis.toMonoidHom from basis.injective).isOfFinOrder_iff.mp fin)
  have charts (v : V) : FreeStar (starLabel t z' P p' v) ∨ CyclicStar (starLabel t z' P p' v) := by
    let _ := localAction a P v
    let _ := non v
    let ρ := basis.toMonoidHom.comp (Fix a v).subtype
    have inj : Injective ρ := basis.injective.comp Subtype.val_injective
    have stabilizer (d : VertexStar t P v) :
        (MulAction.stabilizer (Fix a v) d).map ρ = Subgroup.zpowers (starLabel t z' P p' v d) := by
      dsimp only [ρ]
      rw [← Subgroup.map_map, local_stabilizer a P p z no edge extra, MonoidHom.map_zpowers]
      cases d <;> rfl
    have nz : ∀ d : VertexStar t P v, ¬ IsOfFinOrder (starLabel t z' P p' v d) := by
      rintro (d | u)
      · exact inf' (infinite d.val)
      · exact inf' (live v u)
    rcases local_ v with ⟨cyclic, multi⟩ | ⟨⟨E, fin, nt, ⟨u⟩⟩, ir⟩
    · let _ := cyclic
      let _ := multi
      exact Or.inr (cyclic_chart_of_stabilizers ρ _ stabilizer nz)
    · let _ := flagAction a v
      let _ := finite_tree_star a v finite
      let _ := finiteP v
      let _ := finite_sum_orbits (H := Fix a v) (X := {d : Upper t // incident t d v}) (Y := P v)
      exact Or.inl (natural_free_star ρ inj _ stabilizer nz u ir)
  obtain ⟨r, all⟩ := finite
  have every (d : Upper t) : ∃ (i : Fin r.length) (g : FreeGroup B), g • r.get i = d := by
    obtain ⟨h, mem, g, eq⟩ := all d
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp mem
    refine ⟨i, basis g, ?_⟩
    change moveEdge a (basis.symm (basis g)) (r.get i) = d
    rw [basis.symm_apply_apply, hi]
    exact eq
  have excludes := no_relative_free_product t z' P p' r.get every e₀
    (fun d => change_act basis d (z d) (st d)) (fun d => inf' (infinite d)) charts (basis.symm.trans e)
  intro elliptic
  apply excludes
  intro v u
  simpa only [p', MulEquiv.trans_apply, basis.symm_apply_apply] using elliptic v u

section

variable {B : Type} [Finite B]
variable (a₀ : Action (FreeGroup B) V t) (P₀ : V → Type)
variable [∀ v, MulAction (Fix a₀ v) (P₀ v)] (p₀ : ∀ v, P₀ v → FreeGroup B)

/-- The free-group version of the relative criterion. -/
theorem actual_tree_indecomposable (z : Upper t → FreeGroup B) (no : NoInversion a₀)
    (finite : FiniteEdgeOrbits a₀) (e₀ : Upper t)
    (edge : ∀ e, Fix a₀ e.val ⊓ Fix a₀ (t.parent e.val) = Subgroup.zpowers (z e))
    (infinite : ∀ e, ¬ IsOfFinOrder (z e))
    (extra : ∀ v (u : P₀ v), (MulAction.stabilizer (Fix a₀ v) u).map (Fix a₀ v).subtype =
      Subgroup.zpowers (p₀ v u))
    (live : ∀ v u, ¬ IsOfFinOrder (p₀ v u)) (finiteP : ∀ v, Finite (MulAction.orbitRel.Quotient (Fix a₀ v) (P₀ v)))
    (non : ∀ v, Nonempty (VertexStar t P₀ v)) (local_ : ∀ v, LocalIrreducible a₀ P₀ v)
    {L R : Type} [Group L] [Group R] [Nontrivial L] [Nontrivial R] (e : FreeGroup B ≃* Monoid.Coprod L R) :
    ¬ ∀ v u, ∃ k : Monoid.Coprod L R, k⁻¹ * e (p₀ v u) * k ∈ Monoid.Coprod.inl.range ∨
      k⁻¹ * e (p₀ v u) * k ∈ Monoid.Coprod.inr.range :=
  actual_tree_indecomposable_of_basis a₀ P₀ p₀ (MulEquiv.refl _) z no finite e₀ edge infinite extra live finiteP non local_ e

end

#print axioms actual_tree_indecomposable_of_basis
#print axioms actual_tree_indecomposable
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
