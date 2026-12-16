import WNPlanePreparedCoordinates
import WNPathNextStage

/-! A single normal finite-index subgroup prepares every projection of
a loop block and every conjugate pair of large projections. -/
namespace WNPlane.VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG WellNestedWordProblem.PathCoefficients.Families
attribute [local instance] WNPlane.projectInstance
variable {F G I T : Type} [Group F] [Group G]

structure Prepared (f : I→F→*G) : Prop where
  small : ∀i,Group.IsVirtuallyCyclic (f i).range → SmallOn (f i) ⊤
  large : ∀i j,¬Group.IsVirtuallyCyclic (f i).range → ∀a b:G,
    ((twist a (f i)).eqLocus (twist b (f j))).FiniteIndex → twist a (f i)=twist b (f j)

def Good (b : Block G) := Prepared b.proj

theorem prepare_family [Finite I] [Group.FG F] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (finite : FiniteAction G) (f:I→F→*G) :
    ∃N:Subgroup F,N.FiniteIndex ∧ N.Normal ∧ Prepared (fun i => (f i).comp N.subtype) := by
  classical
  have sm (i:I) : ∃H:Subgroup F,H.FiniteIndex ∧ (Group.IsVirtuallyCyclic (f i).range → SmallOn (f i) H) := by
    by_cases h : Group.IsVirtuallyCyclic (f i).range
    · obtain ⟨H,hi,s⟩ := prepare_small tf m wp _ h
      exact ⟨H,hi,fun _ => s⟩
    · exact ⟨⊤,inferInstance,fun s => False.elim (h s)⟩
  choose H hi smH using sm
  have pr (p:I×I) : ∃A:Subgroup F,A.FiniteIndex ∧ (¬Group.IsVirtuallyCyclic (f p.1).range → ∀c:G,
      ((f p.1).eqLocus (twist c (f p.2))).FiniteIndex → ∀x∈A,f p.1 x=twist c (f p.2) x) := by
    by_cases h : Group.IsVirtuallyCyclic (f p.1).range
    · exact ⟨⊤,inferInstance,fun s => False.elim (s h)⟩
    · obtain ⟨A,ai,r⟩ := uniform_pair tf m wp finite (f p.1) (f p.2) h
      exact ⟨A,ai,fun _ => r⟩
  choose A ai pairs using pr
  let L := (iInf H) ⊓ (iInf A)
  let _ := Subgroup.finiteIndex_iInf hi
  let _ := Subgroup.finiteIndex_iInf ai
  let N := L.normalCore
  let ni : N.FiniteIndex := inferInstance
  refine ⟨N,ni,inferInstance,⟨?_,?_⟩⟩
  · intro i small
    have le : N≤H i := le_trans L.normalCore_le (le_trans inf_le_left (iInf_le H i))
    rcases smH i ((vc_restrict_iff _ N ni).mp small) with tr|⟨a,ia,all⟩
    · exact Or.inl (fun x _ => tr x.val (le x.property))
    · exact Or.inr ⟨a,ia,fun x _ => all x.val (le x.property)⟩
  · intro i j large a b fi
    rw [two_twists] at fi
    let g := twist (a⁻¹*b) (f j)
    have vir : ((f i).eqLocus g).FiniteIndex := restrict_equalizer N ni fi
    have src : ¬Group.IsVirtuallyCyclic (f i).range := fun s => large ((vc_restrict_iff _ N ni).mpr s)
    have le : N≤A (i,j) := le_trans L.normalCore_le (le_trans inf_le_right (iInf_le A _))
    apply MonoidHom.ext
    intro x
    have e := pairs (i,j) src (a⁻¹*b) vir x.val (le x.property)
    have mem : x.val∈(f i).eqLocus (twist (a⁻¹*b) (f j)) := e
    rw [←two_twists] at mem
    exact mem

theorem canSelect (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (finite : FiniteAction G) :
    CanSelect (Good (G:=G)) := by
  intro K _ D _
  let f (j:K×Bool) := (if j.2 then MonoidHom.fst G G else MonoidHom.snd G G).comp
    ((Pi.evalMonoidHom (fun _ : K => G×G) j.1).comp D.subtype)
  obtain ⟨N,ni,_,prep⟩ := prepare_family tf m wp finite f
  exact ⟨N,ni,fun {_} => prep⟩

#print axioms canSelect
end WNPlane.VirtualCentralizer
