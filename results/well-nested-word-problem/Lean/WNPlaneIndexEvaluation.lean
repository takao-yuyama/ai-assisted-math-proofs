import WNPlaneCoherentBlocks
import WNPlaneEvaluationDiscrimination

/-! The universal evaluation factors for an actual prepared family.
Indices of non-virtually-cyclic projections are the maps themselves,
including every conjugate. Integer characters encode the small factors. -/
namespace WNPlane.EvaluationProduct
open VirtualCentralizer
attribute [local instance] WNPlane.projectInstance
variable {F G I:Type} [Group F] [Group G]

def Moving (f:I→F→*G) := {g:F→*G // ∃i,¬Group.IsVirtuallyCyclic (f i).range ∧ ∃c:G,g=twist c (f i)}

theorem large_twist (c:G) (f:F→*G) (large:¬Group.IsVirtuallyCyclic f.range) :
    ¬Group.IsVirtuallyCyclic (twist c f).range := by
  change ¬Group.IsVirtuallyCyclic (((MulAut.conj c).toMonoidHom.comp f).range)
  rw [←MonoidHom.map_range]
  intro small
  let e := f.range.equivMapOfInjective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective
  exact large (Group.IsVirtuallyCyclic.of_injective e.toMonoidHom e.injective)

def movingAt {f:I→F→*G} (i:I) (large:¬Group.IsVirtuallyCyclic (f i).range) (c:G) : Moving f :=
  ⟨twist c (f i),i,large,c,rfl⟩

theorem twist_mul (a c:G) (f:F→*G) : twist a (twist c f)=twist (a*c) f := by
  ext x; simp [mul_assoc]

def moveMap {f:I→F→*G} (c:G) (g:Moving f) : Moving f := ⟨twist c g.val,by
  obtain ⟨i,hi,z,e⟩ := g.property
  exact ⟨i,hi,c*z,e ▸ twist_mul c z (f i)⟩⟩

def ofFamily (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f) : Data F G (Moving f) A.Dir where
  maps := Subtype.val
  map_large := by
    rintro ⟨g,i,large,c,rfl⟩; exact large_twist c _ large
  distinct := by
    rintro ⟨g,i,large,c,rfl⟩ ⟨t,j,_,a,rfl⟩ ne fi
    exact ne (Subtype.ext (prep.large i j large c a fi))
  axes := A.axis
  live := A.live
  different := fun i j ne h => ne (A.unique i j h)

theorem character_of_cyclic (a:G) (live:MullerSchupp.ParentCosets.InfiniteOrder a) (f:F→*G)
    (inside:∀x:F,f x∈Subgroup.zpowers a) : ∃q:Character F,∀x:F,f x=a^(q x).toAdd := by
  classical
  choose k eq using inside
  change ∀x,a^(k x)=f x at eq
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr ((MapDirections.infinite_iff a).mp live)
  let q : Character F := {
    toFun := fun x => Multiplicative.ofAdd (k x)
    map_one' := by change k 1=0; apply inj; change a^(k 1)=a^(0:ℤ); rw [eq,map_one,zpow_zero]
    map_mul' := by intro x y; change k (x*y)=k x+k y; apply inj; change a^(k (x*y))=a^(k x+k y); rw [zpow_add,eq,eq,eq,map_mul] }
  exact ⟨q,fun x => (eq x).symm⟩

abbrev Formal (A:Axes.System G) (f:I→F→*G) := Product F (Moving f) A.Dir

def Ev (A:Axes.System G) (f:I→F→*G) (x:F) : Formal A f→*G :=
  evaluate (fun g:Moving f => g.val) A.axis x

theorem coordinate_word (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f) (i:I) :
    ∃w:Formal A f,∀x:F,Ev A f x w=f i x := by
  classical
  by_cases small : Group.IsVirtuallyCyclic (f i).range
  · rcases prep.aligned i small with tr|⟨d,all⟩
    · exact ⟨1,fun x => (map_one _).trans (tr x (Subgroup.mem_top _)).symm⟩
    · obtain ⟨q,eq⟩ := character_of_cyclic _ (A.live d) (f i) (fun x => all x (Subgroup.mem_top _))
      refine ⟨Monoid.CoprodI.of (i := (.inr d : Moving f⊕A.Dir)) (M:=Factor F) q,?_⟩
      intro x; simpa [Ev,evaluate,evaluateLetter] using (eq x).symm
  · let g := movingAt i small (1:G)
    refine ⟨Monoid.CoprodI.of (i := (.inl g : Moving f⊕A.Dir)) (M:=Factor F) (Multiplicative.ofAdd (1:ℤ)),?_⟩
    intro x
    simp [Ev,evaluate,evaluateLetter,g,movingAt]

#print axioms coordinate_word
end WNPlane.EvaluationProduct
