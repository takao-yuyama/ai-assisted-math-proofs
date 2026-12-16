import WNPlaneCoherentAxes
import WNPlanePreparedBundles

/-! Prepare all small coordinate images in the same ambient system of
cyclic groups. The choice of axes precedes all blocks and variables. -/
namespace WNPlane.VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG WellNestedWordProblem.PathCoefficients.Families
attribute [local instance] WNPlane.projectInstance
variable {F G I T : Type} [Group F] [Group G]

def Aligned (A:Axes.System G) (f:F→*G) (H:Subgroup F) : Prop :=
  (∀x∈H,f x=1) ∨ ∃d:A.Dir,∀x∈H,f x∈Subgroup.zpowers (A.axis d)

theorem align_small [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (A:Axes.System G) (f:F→*G) (small:Group.IsVirtuallyCyclic f.range) :
    ∃H:Subgroup F,H.FiniteIndex ∧ Aligned A f H := by
  classical
  by_cases exists_ : ∃t:F,¬IsOfFinOrder (f t)
  · obtain ⟨t,inf⟩ := exists_
    obtain ⟨d,p,q,hp,hq,e⟩ := A.cover _ ((MapDirections.infinite_iff _).mpr inf)
    let a := (f.rangeRestrict t)^p
    have ah : ¬IsOfFinOrder a := by
      intro fin
      obtain ⟨n,pos,one⟩ := fin.exists_pow_eq_one
      apply inf
      apply isOfFinOrder_iff_pow_eq_one.mpr
      refine ⟨p*n,Nat.mul_pos hp pos,?_⟩
      rw [pow_mul]
      exact congrArg Subtype.val one
    let _ := finite_index_of_infinite_axis a ah
    let H := (Subgroup.zpowers a).comap f.rangeRestrict
    have inside : (f t)^p∈Subgroup.zpowers (A.axis d) := by
      change MullerSchupp.ParentCosets.pow (f t) p=MullerSchupp.ParentCosets.pow (A.axis d) q ∨
        MullerSchupp.ParentCosets.pow (f t) p=(MullerSchupp.ParentCosets.pow (A.axis d) q)⁻¹ at e
      simp only [natPow_project] at e
      rcases e with pos|neg
      · rw [pos]; exact Subgroup.npow_mem_zpowers _ _
      · rw [neg]; exact (Subgroup.zpowers _).inv_mem (Subgroup.npow_mem_zpowers _ _)
    refine ⟨H,inferInstance,Or.inr ⟨d,?_⟩⟩
    intro x hx
    obtain ⟨n,eq⟩ := hx
    have eq' : ((f t)^p)^n=f x := congrArg Subtype.val eq
    rw [←eq']; exact (Subgroup.zpowers _).zpow_mem inside _
  · push Not at exists_
    have tor : IsMulTorsion f.range := by
      rintro ⟨x,y,rfl⟩
      obtain ⟨n,pos,one⟩ := (exists_ y).exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext one⟩
    let _ := MapDirections.torsion_subgroup tf m wp f.range tor
    exact ⟨f.rangeRestrict.ker,Subgroup.finiteIndex_ker _,Or.inl (fun _ h => congrArg Subtype.val h)⟩

structure Adapted (A:Axes.System G) (f:I→F→*G) extends Prepared f where
  aligned : ∀i,Group.IsVirtuallyCyclic (f i).range→Aligned A (f i) ⊤

def AdaptedBlock (A:Axes.System G) (b:Block G) := Adapted A b.proj

theorem prepare_aligned [Finite I] [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (finite:FiniteAction G) (A:Axes.System G) (f:I→F→*G) :
    ∃N:Subgroup F,N.FiniteIndex ∧ N.Normal ∧ Adapted A (fun i => (f i).comp N.subtype) := by
  classical
  obtain ⟨L,li,ln,prep⟩ := prepare_family tf m wp finite f
  have sm (i:I) : ∃K:Subgroup F,K.FiniteIndex ∧ (Group.IsVirtuallyCyclic (f i).range→Aligned A (f i) K) := by
    by_cases s : Group.IsVirtuallyCyclic (f i).range
    · obtain ⟨K,ki,h⟩ := align_small tf m wp A (f i) s; exact ⟨K,ki,fun _ => h⟩
    · exact ⟨⊤,inferInstance,fun h => False.elim (s h)⟩
  choose K ki valid using sm
  let _ := Subgroup.finiteIndex_iInf ki
  let P := L ⊓ iInf K
  let N := P.normalCore
  let ni : N.FiniteIndex := inferInstance
  have sub : N≤L := le_trans P.normalCore_le inf_le_left
  have align (i:I) (small:Group.IsVirtuallyCyclic ((f i).comp N.subtype).range) :
      Aligned A ((f i).comp N.subtype) ⊤ := by
    have inc : N≤K i := le_trans P.normalCore_le (le_trans inf_le_right (iInf_le K i))
    rcases valid i ((vc_restrict_iff _ N ni).mp small) with tr|⟨d,all⟩
    · exact Or.inl (fun x _ => tr x.val (inc x.property))
    · exact Or.inr ⟨d,fun x _ => all x.val (inc x.property)⟩
  refine ⟨N,ni,inferInstance,⟨⟨?_,?_⟩,align⟩⟩
  · intro i small
    rcases align i small with tr|⟨d,all⟩
    · exact Or.inl tr
    · exact Or.inr ⟨A.axis d,A.live d,all⟩
  · intro i j big a b fi
    let g := twist a (f i)
    let t := twist b (f j)
    let _ : (g.eqLocus t).FiniteIndex := restrict_equalizer N ni fi
    have fiL : ((g.comp L.subtype).eqLocus (t.comp L.subtype)).FiniteIndex := by
      change ((g.eqLocus t).comap L.subtype).FiniteIndex
      infer_instance
    have orig : ¬Group.IsVirtuallyCyclic (f i).range := fun h => big ((vc_restrict_iff _ _ ni).mpr h)
    have e := prep.large i j (fun h => orig ((vc_restrict_iff _ L li).mp h)) a b fiL
    apply MonoidHom.ext
    intro x; exact DFunLike.congr_fun e (⟨x.val,sub x.property⟩:L)

theorem canSelect_aligned (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (finite:FiniteAction G) (A:Axes.System G) : CanSelect (AdaptedBlock A) := by
  intro K _ D _
  let f (j:K×Bool) := (if j.2 then MonoidHom.fst G G else MonoidHom.snd G G).comp
    ((Pi.evalMonoidHom (fun _ : K => G×G) j.1).comp D.subtype)
  obtain ⟨N,ni,_,prep⟩ := prepare_aligned tf m wp finite A f
  exact ⟨N,ni,fun {_} => prep⟩

theorem adapted_bundle (A:Axes.System G) (b:Bundle G) (all:∀v,AdaptedBlock A (b.block v)) :
    Adapted A (projection b) := by
  refine ⟨bundle_prepared b (fun i => (all i).toPrepared),?_⟩
  intro j sm
  rw [projection_range] at sm
  rcases (all j.1).aligned j.2 sm with tr|⟨d,inA⟩
  · exact Or.inl (fun x _ => tr (x j.1) (Subgroup.mem_top _))
  · exact Or.inr ⟨d,fun x _ => inA (x j.1) (Subgroup.mem_top _)⟩

#print axioms canSelect_aligned
end WNPlane.VirtualCentralizer
