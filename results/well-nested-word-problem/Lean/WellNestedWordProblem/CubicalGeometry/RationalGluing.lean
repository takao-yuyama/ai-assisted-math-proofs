import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

namespace WellNestedWordProblem.CubicalGeometry.Gluing
open Classical Set Module
open scoped BigOperators

/-- One rational-linear functional can be chosen positive on any
prescribed finite collection of positive real numbers. Applying it to
all weights therefore preserves every rational gluing equation. -/
theorem positive_functional (s:Finset ℝ) (positive:∀r∈s,0<r) :
    ∃L:ℝ→ₗ[ℚ]ℚ,∀r∈s,0<L r := by
  classical
  let I:=Basis.ofVectorSpaceIndex ℚ ℝ
  let b:Basis I ℚ ℝ:=Basis.ofVectorSpace ℚ ℝ
  let good:Set (I→ℝ):=⋂r∈s,{v | 0 < b.constr ℚ v r}
  have cont (r:ℝ):Continuous (fun v:I→ℝ=>b.constr ℚ v r):=by
    simp only [Basis.constr_apply,Finsupp.sum]
    fun_prop
  have op:IsOpen good:=isOpen_biInter_finset (fun r _=>isOpen_lt continuous_const (cont r))
  have base:(b:I→ℝ)∈good:=by
    apply mem_iInter₂.mpr
    intro r hr
    have id:b.constr ℚ (b:I→ℝ)=LinearMap.id:=b.constr_self ℚ LinearMap.id
    change 0<b.constr ℚ (b:I→ℝ) r
    simpa [id] using positive r hr
  have dense:DenseRange (Pi.map (fun _:I=>(fun q:ℚ=>(q:ℝ)))):=DenseRange.piMap (fun _=>Rat.denseRange_cast)
  obtain ⟨q,ok⟩:=dense.exists_mem_open op ⟨_,base⟩
  let L:=b.constr ℚ q
  let inc:ℚ→ₗ[ℚ]ℝ:=Algebra.linearMap ℚ ℝ
  have lift:inc.comp L=b.constr ℚ (Pi.map (fun _:I=>(fun v:ℚ=>(v:ℝ))) q):=by
    apply b.ext
    intro i
    simp [L,inc,Pi.map]
  refine ⟨L,?_⟩
  intro r hr
  have yes:=mem_iInter₂.mp ok r hr
  change (0:ℝ)<b.constr ℚ (Pi.map (fun _:I=>(fun v:ℚ=>(v:ℝ))) q) r at yes
  rw [←lift] at yes
  change 0<((L r:ℚ):ℝ) at yes
  exact_mod_cast yes

/-- After choosing one common denominator the nonnegative real weights
become actual integer multiplicities with exactly the same support and
all homogeneous rational equations preserved. -/
theorem integer_weights {I:Type} [Fintype I] (w:I→ℝ) (nonneg:∀i,0≤w i) :
    ∃a:I→ℕ,(∀i,0<a i ↔ 0<w i) ∧
      ∀r:I→ℚ,(∑i,(r i:ℝ)*w i)=0 → (∑i,r i*(a i:ℚ))=0 := by
  classical
  let S:=(Finset.univ.image w).filter (0<·)
  obtain ⟨L,pos⟩:=positive_functional S (fun r hr=>(Finset.mem_filter.mp hr).2)
  let q (i:I):=L (w i)
  have qpos (i:I):0<q i ↔ 0<w i:=by
    by_cases h:0<w i
    · exact iff_of_true (pos _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),h⟩)) h
    · have zero:w i=0:=le_antisymm (le_of_not_gt h) (nonneg i)
      simp [q,zero]
  have qnn (i:I):0≤q i:=by
    by_cases h:0<w i
    · exact ((qpos i).mpr h).le
    · simp [q,le_antisymm (le_of_not_gt h) (nonneg i)]
  let D:=∏i,(q i).den
  have dpos:0<D:=Finset.prod_pos (by intro i _; exact (q i).den_pos)
  have mult (i:I):∃k:ℕ,D=(q i).den*k:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k factor using mult
  let a (i:I):=(q i).num.toNat*k i
  have scaled (i:I):(a i:ℚ)=q i*(D:ℚ):=by
    have numerator:((q i).num:ℚ)=q i*((q i).den:ℚ):=
      (div_eq_iff (by exact_mod_cast (q i).den_ne_zero)).mp (q i).num_div_den
    have int_eq:((q i).num.toNat:ℤ)=(q i).num:=Int.toNat_of_nonneg (Rat.num_nonneg.mpr (qnn i))
    have cast:((q i).num.toNat:ℚ)=((q i).num:ℚ):=by exact_mod_cast int_eq
    rw [show a i=(q i).num.toNat*k i from rfl,Nat.cast_mul,cast,numerator,factor i,Nat.cast_mul,mul_assoc]
  refine ⟨a,?_,?_⟩
  · intro i
    have rat:(0:ℚ)<D:=by exact_mod_cast dpos
    rw [←qpos]
    have aa:(0:ℚ)<(a i:ℚ) ↔ 0<q i:=by rw [scaled,mul_pos_iff_of_pos_right rat]
    exact_mod_cast aa
  · intro r zero
    have linear:L (∑i,r i • w i)=0:=by
      rw [show (∑i,r i • w i)=0 from by simpa [Rat.smul_def] using zero,map_zero]
    have eq:(∑i,r i*q i)=0:=by simpa [q,map_sum,map_smul,smul_eq_mul] using linear
    simp only [scaled,←mul_assoc,←Finset.sum_mul,eq,zero_mul]

end WellNestedWordProblem.CubicalGeometry.Gluing
#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.integer_weights
