import WellNestedWordProblem.CubicalGeometry.CellQuotients
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Finite-order elements of the ambient group are visible in the
finite quotients of a finite family of actual cube stabilizers.
The only further requirement for these local quotients to eliminate
ambient torsion is finite-index extension of their kernels. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.Quasiconvex Classical
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

def Good (c:Finset (Orientation seeds)) := IsDualCube c ∧ ∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v

theorem free_normal {X:Type} [Group X] (F:Subgroup X) [F.FiniteIndex] [IsFreeGroup F] :
    ∃N:FiniteIndexNormalSubgroup X,∀x∈N,IsOfFinOrder x→x=1 := by
  let _ : IsMulTorsionFree F :=
    (IsFreeGroup.toFreeGroup F).injective.isMulTorsionFree (IsFreeGroup.toFreeGroup F).toMonoidHom
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup F.normalCore,?_⟩
  intro x hx tor
  let x':F := ⟨x,F.normalCore_le hx⟩
  obtain ⟨n,p,eq⟩ := tor.exists_pow_eq_one
  have local_ : x'^n=1 := Subtype.ext eq
  have unit : x'=1 := IsMulTorsionFree.pow_left_injective (Nat.ne_of_gt p) (local_.trans (one_pow n).symm)
  exact congrArg Subtype.val unit

theorem translate_stabilizer {c:Finset (Orientation seeds)} (x:G) {g:G} (hg:g∈stabilizer c) :
    x*g*x⁻¹∈stabilizer (c.image (translateChoice x)) := by
  rw [preserves_iff,Finset.image_image]
  have yes : c.image (translateChoice g)=c := preserves_iff.mp hg
  have eq (a:Orientation seeds) : translateChoice (x*g*x⁻¹) (translateChoice x a)=translateChoice x (translateChoice g a) := by
    simp [translateChoice_mul,mul_assoc]
  simp only [Function.comp_def,eq]
  exact (Finset.image_image (f:=translateChoice g) (g:=translateChoice x) (s:=c)).symm.trans (congrArg (Finset.image (translateChoice x)) yes)

structure LocalFamily (seeds:List (Set G)) where
  cells : Finset (Finset (Orientation seeds))
  good : ∀r∈cells,Good r
  cover : ∀c,Good c→∃x:G,c.image (translateChoice x)∈cells
  kernel : ∀r:cells,FiniteIndexNormalSubgroup (stabilizer r.val)
  torsion : ∀g:G,g≠1→IsOfFinOrder g→∃(r:cells) (x:G) (a:stabilizer r.val),
      a.val=x*g*x⁻¹ ∧ a∉kernel r

theorem local_family (disc:Discrete seeds)
    (cofinite:∃reps:Finset (Finset (Orientation seeds)),∀c,Good c→∃x:G,c.image (translateChoice x)∈reps)
    (vf:∀v:Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) v→FreeSub (orientationStabilizer v)) :
    Nonempty (LocalFamily seeds) := by
  classical
  obtain ⟨reps,cover⟩ := cofinite
  let R := reps.filter Good
  have good (r:R) : Good r.val := (Finset.mem_filter.mp r.property).2
  have local_ (r:R) : ∃N:FiniteIndexNormalSubgroup (stabilizer r.val),∀a∈N,IsOfFinOrder a→a=1 := by
    obtain ⟨v,mem,_,_,_,_⟩ := (good r).1
    obtain ⟨F,i,f⟩ := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp (stabilizer_free _ v mem (vf v ((good r).2 v mem)))
    exact free_normal F
  choose kernel safe using local_
  have covers (c) (hc:Good c) : ∃x:G,c.image (translateChoice x)∈R := by
    obtain ⟨x,mem⟩ := cover c hc
    refine ⟨x,Finset.mem_filter.mpr ⟨mem,translate_cube x hc.1,?_⟩⟩
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact principal_component_invariant disc x (hc.2 u hu)
  refine ⟨⟨R,fun _ h=>(Finset.mem_filter.mp h).2,covers,kernel,?_⟩⟩
  intro g ne tor
  obtain ⟨c,cube,reach,fix⟩ := torsion_fixed_cell g tor disc
  obtain ⟨x,inside⟩ := covers c ⟨cube,reach⟩
  let r := c.image (translateChoice x)
  let i:R := ⟨r,inside⟩
  let a:stabilizer r := ⟨x*g*x⁻¹,translate_stabilizer x (preserves_iff.mpr fix)⟩
  refine ⟨i,x,a,rfl,?_⟩
  intro mem
  have ft : IsOfFinOrder a := by
    obtain ⟨k,p,eq⟩ := tor.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,p,Subtype.ext ?_⟩
    change (x*g*x⁻¹)^k=1
    simp [conj_pow,eq]
  have one := congrArg Subtype.val (safe i a mem ft)
  change x*g*x⁻¹=1 at one
  exact ne (by simpa [mul_assoc] using congrArg (fun y:G=>x⁻¹*(y*x)) one)

theorem finite_extension_kernels (L:LocalFamily seeds)
    (extend_:∀r:L.cells,∃N:FiniteIndexNormalSubgroup G,
      ∀a:stabilizer r.val,a.val∈N→a∈L.kernel r) :
    ∃N:FiniteIndexNormalSubgroup G,∀g∈N,IsOfFinOrder g → g=1 := by
  classical
  choose N local_ using extend_
  let K := ⨅r:L.cells,(N r).toSubgroup
  let _ : K.FiniteIndex := Subgroup.finiteIndex_iInf fun r=>(N r).isFiniteIndex'
  let _ : K.Normal := ⟨fun g hg x=>Subgroup.mem_iInf.mpr fun r=>(N r).isNormal'.conj_mem g (Subgroup.mem_iInf.mp hg r) x⟩
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup K,?_⟩
  intro g mem tor
  by_contra ne
  obtain ⟨r,x,a,eq,live⟩ := L.torsion g ne tor
  apply live (local_ r a ?_)
  rw [eq]; exact (N r).isNormal'.conj_mem g (Subgroup.mem_iInf.mp mem r) x

#print axioms local_family
#print axioms finite_extension_kernels
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
