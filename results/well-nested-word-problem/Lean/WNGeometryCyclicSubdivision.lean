import WNGeometryCutPairActions
import WNGeometryTorsionFreeCyclic

/-! Barycentric subdivision gives the usual inversion-free splitting
action. For a torsion-free group every edge stabilizer in this action
is isomorphic to the infinite cyclic group. -/
namespace WellNestedWordProblem.Geometry.CyclicStabilizers
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] Electric.Combing.toGroup
variable {G V:Type} [GroupLaw G] {D:Rooted V}

def fixes (A:Action G V D) (v:V) : Subgroup G where
  carrier := {g | A.act g v=v}
  one_mem' := A.unit v
  mul_mem' {g h} hg hh := (A.mul g h v).trans ((congrArg (A.act g) hh).trans hg)
  inv_mem' {g} hg := by
    have eq:=A.mul g⁻¹ g v; change A.act (g⁻¹*g) v=A.act g⁻¹ (A.act g v) at eq
    rw [inv_mul_cancel,show A.act 1 v=v from A.unit v,show A.act g v=v from hg] at eq; exact eq.symm

theorem fixed_midpoint (A:Action G V D) (e:Upper D) (g:G) :
    moveEdge A g e=e ↔ (A.act g e.val=e.val ∧ A.act g (D.parent e.val)=D.parent e.val) ∨
      (A.act g e.val=D.parent e.val ∧ A.act g (D.parent e.val)=e.val) := by
  have image:=moveEdge_spec A g e
  constructor
  · intro eq; rw [eq] at image
    exact image.elim (fun ⟨l,r⟩=>Or.inl ⟨l.symm,r.symm⟩) (fun ⟨l,r⟩=>Or.inr ⟨r.symm,l.symm⟩)
  · intro h; apply ends_unique D image
    exact h.elim (fun ⟨l,r⟩=>Or.inl ⟨l.symm,r.symm⟩) (fun ⟨l,r⟩=>Or.inr ⟨r.symm,l.symm⟩)

private theorem stabilizer_of_half (A:Action G V D) (e:Upper D) (v:V) (inc:v=e.val ∨ v=D.parent e.val)
    (H:Subgroup G) (spec:∀g,g∈H ↔ (A.act g e.val=e.val ∧ A.act g (D.parent e.val)=D.parent e.val) ∨
      (A.act g e.val=D.parent e.val ∧ A.act g (D.parent e.val)=e.val))
    (z:H) (inj:Function.Injective (fun j:Int=>z^j)) (idx:(Subgroup.zpowers z).FiniteIndex)
    (tf:∀x:G,IsOfFinOrder x → x=1) :
    Nonempty (Multiplicative ℤ≃*(fixes (subdivide A) (.inl v) ⊓ fixes (subdivide A) (.inr e):Subgroup G)) := by
  classical
  let K:=fixes (subdivide A) (.inl v) ⊓ fixes (subdivide A) (.inr e)
  have sub:K≤H := by intro g hg; exact (spec g).mpr ((fixed_midpoint A e g).mp (Sum.inr.inj hg.2))
  let _ : Group.IsVirtuallyCyclic H := ⟨⟨Subgroup.zpowers z,inferInstance,idx⟩⟩
  let _ : IsCyclic H := torsionfree_cyclic (fun x tor=>by
    apply Subtype.ext; apply tf
    obtain ⟨n,pn,pw⟩:=tor.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pn,congrArg Subtype.val pw⟩)
  let _ : IsCyclic K := Subgroup.isCyclic_of_le sub
  have square:A.act (z.val*z.val) e.val=e.val ∧ A.act (z.val*z.val) (D.parent e.val)=D.parent e.val := by
    rcases (spec z.val).mp z.property with ⟨l,r⟩|⟨l,r⟩ <;>
      exact ⟨(A.mul _ _ _).trans (by rw [l]; assumption),(A.mul _ _ _).trans (by rw [r]; assumption)⟩
  have asVertex:A.act (z.val*z.val) v=v := inc.elim (fun eq=>eq ▸ square.1) (fun eq=>eq ▸ square.2)
  let y:K:=⟨z.val*z.val,congrArg Sum.inl asVertex,congrArg Sum.inr ((fixed_midpoint A e _).mpr (Or.inl square))⟩
  let _ : Infinite K := Infinite.of_injective (fun i:Int=>y^i) (by
    intro i j eq
    have power:=congrArg Subtype.val eq
    change (z.val*z.val)^i=(z.val*z.val)^j at power
    have eq': z^((2:Int)*i)=z^((2:Int)*j) := by apply Subtype.ext; simpa [zpow_mul,pow_two] using power
    exact mul_left_cancel₀ (by decide : (2:Int)≠0) (inj eq'))
  exact ⟨intEquivOfZPowersEqTop _ (isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic K›).choose_spec⟩

def CyclicSplitting (G:Type) [GroupLaw G] := ∃(V:Type) (D:Rooted V) (A:Action G V D),
  NoInversion A ∧ FiniteOrbits A ∧ FiniteEdgeOrbits A ∧ (¬∃v,∀g,A.act g v=v) ∧
  ∀u v,D.Adj u v → Nonempty (Multiplicative ℤ≃*(fixes A u ⊓ fixes A v:Subgroup G))

theorem subdivided_data (A:Action G V D) (vs:FiniteOrbits A) (es:FiniteEdgeOrbits A)
    (free:¬∃v,∀g,A.act g v=v)
    (edges:∀u v,D.Adj u v → (¬∀g,(A.act g u=u ∧ A.act g v=v) ∨ (A.act g u=v ∧ A.act g v=u)) ∧
      ∃H:Subgroup G,(∀g,g∈H ↔ (A.act g u=u ∧ A.act g v=v) ∨ (A.act g u=v ∧ A.act g v=u)) ∧
        ∃z:H,Function.Injective (fun j:Int=>z^j) ∧ (Subgroup.zpowers z).FiniteIndex)
    (tf:∀x:G,IsOfFinOrder x → x=1) :
    let B:=subdivide A
    NoInversion B ∧ FiniteOrbits B ∧ FiniteEdgeOrbits B ∧ (¬∃v,∀g,B.act g v=v) ∧
      ∀u v,(subdivided D).Adj u v → Nonempty (Multiplicative ℤ≃*(fixes B u ⊓ fixes B v:Subgroup G)) := by
  classical
  refine ⟨no_inversions A,finite_orbits A vs es,finite_subedges A es,?_,?_⟩
  · rintro ⟨v,hold⟩
    cases v with
    | inl x => exact free ⟨x,fun g=>Sum.inl.inj (hold g)⟩
    | inr e =>
      have adj:D.Adj e.val (D.parent e.val):=Or.inl ⟨e.property,rfl⟩
      exact (edges _ _ adj).1 (fun g=>(fixed_midpoint A e g).mp (Sum.inr.inj (hold g)))
  · have half (v:V) (e:Upper D) (adj:(subdivided D).Adj (.inl v) (.inr e)) :
        Nonempty (Multiplicative ℤ≃*(fixes (subdivide A) (.inl v) ⊓ fixes (subdivide A) (.inr e):Subgroup G)) := by
      obtain ⟨_,H,exactH,z,inj,idx⟩:=edges e.val (D.parent e.val) (Or.inl ⟨e.property,rfl⟩)
      exact stabilizer_of_half A e v ((incident _ _).mp adj) H exactH z inj idx tf
    intro u v adj
    rcases different_types adj with ⟨w,e,rfl,rfl⟩|⟨w,e,rfl,rfl⟩
    · exact half _ _ adj
    · rw [inf_comm]; exact half _ _ (adj_swap _ adj)

theorem subdivide_cyclic (act:CyclicTreeAction G) (tf:∀x:G,IsOfFinOrder x → x=1) : CyclicSplitting G := by
  obtain ⟨V,D,A,vs,es,free,edges⟩:=act
  exact ⟨_,_,_,subdivided_data A vs es free edges tf⟩

#print axioms subdivide_cyclic
end WellNestedWordProblem.Geometry.CyclicStabilizers
