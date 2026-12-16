import WNGeometryBoundedCancellation

/-! Distinct positive powers of an axis cannot be conjugate. Consequently
some conjugate of a positive power admits an arbitrarily long shortest
word all of whose cyclic rotations are geodesic. -/
namespace WellNestedWordProblem.Geometry.AxisSpelling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Powers WellNestedWordProblem.Geometry.Electric.Combing
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
attribute [local instance] toGroup

private theorem compare [DecidableEq I] (big : BigPowers A.gen) (i j : I) (p q : Int)
    (e : A.gen i^p=A.gen j^q) : (if i=j then p else 0)=q := by
  classical
  have vanishes (n : Nat) : eval A.gen n [(i,p),(j,-q)]=1 := by
    simp [eval,integerPower,neg_mul,zpow_neg,zpow_mul,e]
    exact mul_inv_cancel _
  have proj := projection_zero big j [(i,p),(j,-q)] vanishes
  simp only [projection,ite_true,add_zero] at proj
  omega

/-- Distinct positive powers of a chosen generator have distinct conjugacy classes. -/
theorem conjugate_positive_powers (big : BigPowers A.gen) (j : J) (x : G)
    (u v : Nat) (positive : 0<v)
    (eq : x*A.gen (A.base j)^u*x⁻¹=A.gen (A.base j)^v) : u=v := by
  classical
  have transport := A.transport x j (u:Int)
  simp only [integerPower,zpow_natCast] at transport
  change x*A.gen (A.base j)^u*x⁻¹=A.gen (A.atPoint x j)^(sign (A.flip x j) (u:Int)) at transport
  have z : A.gen (A.atPoint x j)^(sign (A.flip x j) (u:Int))=A.gen (A.base j)^(v:Int) := by
    simpa using transport.symm.trans eq
  have r := compare big _ _ _ _ z
  split at r
  · cases flag : A.flip x j <;> simp [sign,flag] at r <;> omega
  · omega

/-- For any prescribed ball, some power has no conjugates in that ball. -/
theorem outside_conjugacy_ball (m : Marking ev) (big : BigPowers A.gen) (j : J) (R : Nat) :
    ∃ n : Nat, 0<n ∧ ∀ x:G,R<m.norm.len (x*A.gen (A.base j)^n*x⁻¹) := by
  classical
  by_contra! bounded
  choose c hc using fun k : Nat => bounded (k+1) (by omega)
  let z (k : Nat) := c k*A.gen (A.base j)^(k+1)*(c k)⁻¹
  let all := MullerSchupp.Treewidth.finiteBall m 1 R
  have incl (k) : z k∈all := by
    apply MullerSchupp.Treewidth.contains_ball
    change m.norm.len (GroupLaw.mul (GroupLaw.inv GroupLaw.one) (z k))≤R
    change m.norm.len ((1:G)⁻¹*z k)≤R
    simpa [z] using hc k
  let f (k:Nat) : {v:G // v∈all} := ⟨z k,incl k⟩
  have inj : Function.Injective f := by
    intro k l e
    have same : z k=z l := congrArg Subtype.val e
    have eq : ((c l)⁻¹*c k)*A.gen (A.base j)^(k+1)*((c l)⁻¹*c k)⁻¹=A.gen (A.base j)^(l+1) := by
      calc _ = (c l)⁻¹*z k*c l := by dsimp [z]; group
           _ = _ := by rw [same]; dsimp [z]; group
    have v := conjugate_positive_powers big j _ (k+1) (l+1) (by omega) eq
    omega
  exact (Finite.false (α:=Nat) (Finite.of_injective f inj))

/-- The shortest representative in that conjugacy class certifies every
cyclic rotation by comparing with the least conjugacy length. -/
theorem long_cyclic_word (m : Marking ev) (big : BigPowers A.gen) (j : J) (R:Nat) :
    ∃ (n : Nat) (x : G) (w : List T), 0<n ∧ R<w.length ∧ read ev w=x*A.gen (A.base j)^n*x⁻¹ ∧
      ∀u v,w=u++v → (v++u).length=m.norm.len (read ev (v++u)) := by
  classical
  obtain ⟨n,pos,all⟩ := outside_conjugacy_ball m big j R
  let a := A.gen (A.base j)^n
  have ex : ∃k:Nat,∃x:G,m.norm.len (x*a*x⁻¹)=k := ⟨_,1,rfl⟩
  obtain ⟨x,minim⟩ := Nat.find_spec ex
  obtain ⟨w,rw,len⟩ := m.shortest (x*a*x⁻¹)
  refine ⟨n,x,w,pos,by rw [len]; exact all x,rw,?_⟩
  intro u v split
  have e : read ev u*read ev v=x*a*x⁻¹ := by
    change GroupLaw.mul (read ev u) (read ev v)=x*a*x⁻¹
    simpa [split,read_append] using rw
  let t := (read ev u)⁻¹*x
  have rot : t*a*t⁻¹=read ev (v++u) := by
    rw [read_append]
    change t*a*t⁻¹= read ev v*read ev u
    calc _ = (read ev u)⁻¹*(x*a*x⁻¹)*read ev u := by dsimp [t]; group
         _ = _ := by rw [←e]; group
  have lower : Nat.find ex≤m.norm.len (read ev (v++u)) := Nat.find_min' ex ⟨t,congrArg m.norm.len rot⟩
  have upper := m.read_le (v++u)
  have same : (v++u).length=w.length := by simp [split,add_comm]
  rw [same,len,minim] at upper ⊢
  omega

#print axioms long_cyclic_word
end WellNestedWordProblem.Geometry.AxisSpelling
