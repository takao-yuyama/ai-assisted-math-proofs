import WNGraphPairWhiteheadConnected
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

abbrev Side (b:E→Bool) (c:Bool) := {e:E // b e=c}
abbrev Factors (b:E→Bool) := Monoid.Coprod (FreeGroup (Side b true)) (FreeGroup (Side b false))

def separate (b:E→Bool) : FreeGroup E →* Factors b := FreeGroup.lift fun e=> if h:b e=true then
  Monoid.Coprod.inl (FreeGroup.of (⟨e,h⟩:Side b true))
  else Monoid.Coprod.inr (FreeGroup.of (⟨e,Bool.eq_false_iff.mpr h⟩:Side b false))

def reunite (b:E→Bool) : Factors b→* FreeGroup E :=
  Monoid.Coprod.lift (FreeGroup.map Subtype.val) (FreeGroup.map Subtype.val)

def decomposition (b:E→Bool) : FreeGroup E≃*Factors b where
  toFun := separate b
  invFun := reunite b
  left_inv := by
    suffices eq:(reunite b).comp (separate b)=MonoidHom.id _ from DFunLike.congr_fun eq
    apply FreeGroup.ext_hom
    intro e
    cases h:b e <;> simp [reunite,separate,h]
  right_inv := by
    suffices eq:(separate b).comp (reunite b)=MonoidHom.id _ from DFunLike.congr_fun eq
    apply Monoid.Coprod.hom_ext <;> apply FreeGroup.ext_hom <;> rintro ⟨e,he⟩ <;>
      simp [separate,reunite,he]
  map_mul' := map_mul _

def factor (b:E→Bool) : Bool→Subgroup (Factors b)
  | true => Monoid.Coprod.inl.range
  | false => Monoid.Coprod.inr.range

theorem side_mem (b:E→Bool) (c:Bool) (w:List (Direction E)) (hs:∀d∈w,b d.1=c) :
    decomposition b (eval w)∈factor b c := by
  induction w with
  | nil => exact (factor b c).one_mem
  | cons d ds ih =>
    rw [eval_cons,map_mul]
    apply (factor b c).mul_mem _ (ih (fun e he=>hs e (List.mem_cons_of_mem _ he)))
    obtain ⟨e,bit⟩:=d
    have h:b e=c := hs (e,bit) (List.mem_cons_self ..)
    have gen : decomposition b (FreeGroup.of e)∈factor b c := by
      cases c with
      | false =>
        refine ⟨FreeGroup.of (⟨e,h⟩:Side b false),?_⟩
        simp [decomposition,separate,h]
      | true =>
        refine ⟨FreeGroup.of (⟨e,h⟩:Side b true),?_⟩
        simp [decomposition,separate,h]
    cases bit with
    | false => simpa only [letter,map_inv] using (factor b c).inv_mem gen
    | true => exact gen

/-- A free product with both factors nontrivial in which each of the
specified conjugacy classes is elliptic. -/
def HasFreeSplitting (w:Multiword I E) : Prop :=
  ∃(A B:Type) (_:Group A) (_:Group B) (_:Nontrivial A) (_:Nontrivial B),
    ∃e:FreeGroup E≃*Monoid.Coprod A B,∀i,∃g:Monoid.Coprod A B,
      g⁻¹*e (eval (w i))*g∈Monoid.Coprod.inl.range ∨ g⁻¹*e (eval (w i))*g∈Monoid.Coprod.inr.range

theorem free_splitting {w v:Multiword I E} (h:Represents w v) (split:SplitsBasis v) : HasFreeSplitting w := by
  obtain ⟨b,⟨x,hx⟩,⟨y,hy⟩,rows⟩:=split
  let _ : Nonempty (Side b true):=⟨⟨x,hx⟩⟩
  let _ : Nonempty (Side b false):=⟨⟨y,hy⟩⟩
  obtain ⟨φ,eq⟩:=h
  refine ⟨FreeGroup (Side b true),FreeGroup (Side b false),inferInstance,inferInstance,
    inferInstance,inferInstance,φ.trans (decomposition b),fun i=>?_⟩
  obtain ⟨g,hg⟩:=eq i
  obtain ⟨c,hc⟩:=rows i
  refine ⟨decomposition b g,?_⟩
  have inside:=side_mem b c _ hc
  rw [hg,map_mul,map_mul,map_inv] at inside
  cases c
  · exact Or.inr inside
  · exact Or.inl inside

theorem support_of_nonsplit [Nontrivial E] {w:Multiword I E} (none:¬SplitsBasis w) : FullSupport w := by
  classical
  intro e
  by_contra missing
  obtain ⟨v,ne⟩:=exists_ne e
  let b (j:E):=decide (j=e)
  refine none ⟨b,⟨e,by simp [b]⟩,⟨v,by simp [b,ne]⟩,fun i=>⟨false,fun d hd=>?_⟩⟩
  have h:d.1≠e:=fun eq=>missing ⟨i,d,hd,eq⟩
  simp [b,h]

/-- An unsplittable free-group pair of rank at least two admits a
marking in which its Whitehead graph is connected and stays connected
after deleting any generator direction. -/
theorem irreducible_marking [Fintype I] [Nontrivial E] (w:Multiword I E) (irred:¬HasFreeSplitting w) :
    ∃v:Multiword I E,Represents w v ∧ FullSupport v ∧ ConnectedTurns v ∧ ∀a,ConnectedAfter v a := by
  classical
  obtain ⟨v,rep,min⟩:=minimize w
  have ns:¬SplitsBasis v:=fun h=>irred (free_splitting rep h)
  have full:=support_of_nonsplit ns
  have conn:=connected min full ns
  exact ⟨v,rep,full,conn,no_cut_vertex min conn⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.irreducible_marking
