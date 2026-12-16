import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraphFilling
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteChambers

/-! Every component of the actual terminal augmented chamber admits
peripherally finite fillings with a normal finite-index free
subgroup. The filling kernel is the normal closure of the prescribed
normal subgroups of the red component groups, based by paths. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.EndCells
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Frames WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
noncomputable section
variable {L V I:Type} {E:L→L→Prop} {X:Canonical.Local E V} [Finite V] [Finite L]
variable (Z:I→Peripheral X) (t:Mask X) (o:FreeGroupoid (EndCells Z t))
abbrev redIndex:=Index (Red Z)
def equivalenceAt : End o ≃* End ((attachmentEquivalence Z t).functor.obj o) :=
  (attachmentEquivalence Z t).fullyFaithfulFunctor.mulEquivEnd o

def peripheralAt (i:redIndex Z):LocalGroup i→*End o:=
  (equivalenceAt Z t o).symm.toMonoidHom.comp (localAt (ports Z t) _ i)

variable (N:(i:redIndex Z)→Subgroup (LocalGroup i)) [∀i,(N i).Normal]
abbrev relations := ⋃i,((N i).map (peripheralAt Z t o i):Set (End o))
abbrev kernel:=Subgroup.normalClosure (relations Z t o N)

def afterFilling : End o ⧸ kernel Z t o N ≃* End ((attachmentEquivalence Z t).functor.obj o) ⧸
    nucleus (ports Z t) N ((attachmentEquivalence Z t).functor.obj o) := by
  let e:=equivalenceAt Z t o
  let j:=(attachmentEquivalence Z t).functor.obj o
  let A:=ports Z t
  let P:=fun (i:redIndex Z)=>localAt A j i
  let set_:Set (End j):=⋃i,((N i).map (P i):Set (End j))
  have pull:relations Z t o N=e⁻¹' set_:=by
    ext h
    constructor
    · intro m
      obtain ⟨i,n,hn,rfl⟩:=Set.mem_iUnion.mp m
      refine Set.mem_iUnion.mpr ⟨i,n,hn,?_⟩
      exact (e.apply_symm_apply _).symm
    · intro m
      obtain ⟨i,n,hn,eq⟩:=Set.mem_iUnion.mp m
      exact Set.mem_iUnion.mpr ⟨i,n,hn,(congrArg e.symm eq).trans (e.symm_apply_apply _)⟩
  let q:End j→*End j ⧸ nucleus A N j:=QuotientGroup.mk' _
  let f:=q.comp e.toMonoidHom
  have equal:kernel Z t o N=f.ker:=by
    rw [kernel,pull,Subgroup.comap_normalClosure set_ e]
    ext h
    change e h∈nucleus A N j ↔ QuotientGroup.mk' (nucleus A N j) (e h)=1
    exact (QuotientGroup.eq_one_iff (N:=nucleus A N j) (e h)).symm
  exact (QuotientGroup.quotientMulEquivOfEq equal).trans (QuotientGroup.quotientKerEquivOfSurjective f
    ((QuotientGroup.mk'_surjective _).comp e.surjective))

theorem terminal_quotient [Finite I] [∀i,Finite (Z i).W] [∀i,(N i).FiniteIndex] :
    (∃K:Subgroup (End o ⧸ kernel Z t o N),K.Normal ∧ K.FiniteIndex ∧ IsFreeGroup K) ∧
      VirtualFiniteSpecialModel (End o ⧸ kernel Z t o N) := by
  let e:=(afterFilling Z t o N).symm
  let j:=(attachmentEquivalence Z t).functor.obj o
  obtain ⟨K,norm,idx,fr⟩:=free_normal (ports Z t) N j
  refine ⟨⟨K.map e.toMonoidHom,Subgroup.Normal.map norm e.toMonoidHom e.surjective,
    Subgroup.FiniteIndex.map_of_surjective K e.surjective,IsFreeGroup.ofMulEquiv (e.subgroupMap K)⟩,?_⟩
  exact model_transport e (finite_model (ports Z t) N j)

#print axioms terminal_quotient
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.EndCells

