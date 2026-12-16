import WNSurfaceGraphWreathRank
import Mathlib.GroupTheory.Index
namespace WellNestedWordProblem.SurfaceGraph.Count.Seams
variable {P V E:Type} [Group P] (s:Seams P V E)

def errorHom (root:E) : (V→Lamp)→*({e:E // e≠root}→Lamp) where
  toFun a i := FreeGroup.lift a (s.first i.val)*(FreeGroup.lift a (s.second i.val))⁻¹
  map_one' := by
    have id : FreeGroup.lift (1:V→Lamp)=1 := FreeGroup.ext_hom _ _ (fun i=>by simp)
    funext i; simp [id]
  map_mul' a b := by
    have eq : FreeGroup.lift (a*b)=FreeGroup.lift a*FreeGroup.lift b := FreeGroup.ext_hom _ _ (fun i=>by simp)
    funext i; simp [eq,mul_comm,mul_left_comm,mul_assoc]

def Realizes := ∀(a:V→Lamp) (t:E→Lamp),
  (∀e,FreeGroup.lift a (s.first e)=FreeGroup.lift a (s.second e))→
  ∃f:P→*Lamp,(∀i,f (s.vertex i)=a i) ∧ ∀e,f (s.seam e)=t e

def Dependent (root:E) := ∀(a:V→Lamp),(∀e,e≠root→FreeGroup.lift a (s.first e)=FreeGroup.lift a (s.second e))→
  FreeGroup.lift a (s.first root)=FreeGroup.lift a (s.second root)

theorem allMatch (root:E) (dep:s.Dependent root) (a:(s.errorHom root).ker) (e:E) :
    FreeGroup.lift a.val (s.first e)=FreeGroup.lift a.val (s.second e) := by
  have other (j:E) (hj:j≠root) : FreeGroup.lift a.val (s.first j)=FreeGroup.lift a.val (s.second j) := by
    have eq : s.errorHom root a.val=1 := a.property
    exact mul_inv_eq_one.mp (congrFun eq ⟨j,hj⟩)
  by_cases h:e=root
  · exact h ▸ dep a.val other
  · exact other e h

theorem lower_rank {B:Type} [Finite B] [Finite V] [Finite E] (f:FreeGroup B≃*P) (root:E)
    (dep:s.Dependent root) (univ:s.Realizes) : Nat.card V<Nat.card B := by
  classical
  let _ : Fintype E := Fintype.ofFinite _
  let A := (s.errorHom root).ker
  let D := {e:E // e≠root}
  let sol (z:A×(E→Lamp)) : P→*Lamp := (univ z.1.val z.2 (s.allMatch root dep z.1)).choose
  have read (z:A×(E→Lamp)) := (univ z.1.val z.2 (s.allMatch root dep z.1)).choose_spec
  let encode (z:A×(E→Lamp)) (i:B) := sol z (f (FreeGroup.of i))
  have inj : Function.Injective encode := by
    intro z w eq
    have hom : (sol z).comp f.toMonoidHom=(sol w).comp f.toMonoidHom := FreeGroup.ext_hom _ _ (congrFun eq)
    have same (x:P) : sol z x=sol w x := by simpa using DFunLike.congr_fun hom (f.symm x)
    apply Prod.ext
    · exact Subtype.ext (funext (fun i=>((read z).1 i).symm.trans ((same (s.vertex i)).trans ((read w).1 i))))
    · exact funext (fun e=>((read z).2 e).symm.trans ((same (s.seam e)).trans ((read w).2 e)))
  have count:=Nat.card_le_card_of_injective encode inj
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,lamps] at count
  have size := (s.errorHom root).ker.card_mul_index
  rw [Subgroup.index_ker,Nat.card_fun,lamps] at size
  have small := Nat.card_le_card_of_injective (s.errorHom root).range.subtype Subtype.val_injective
  rw [Nat.card_fun,lamps] at small
  have terms : Nat.card E=Nat.card D+1 := by
    change Nat.card E=Nat.card {e:E // e≠root}+1
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype]
    have erase : Finset.univ.filter (fun e:E=>e≠root)=Finset.univ.erase root := by ext e; simp
    rw [erase]; exact (Finset.card_erase_add_one (Finset.mem_univ root)).symm
  have cap : 2^Nat.card V≤Nat.card A*2^Nat.card D := by rw [←size]; exact Nat.mul_le_mul_left _ small
  rw [terms,pow_succ,←Nat.mul_assoc] at count
  have more : 2^Nat.card V<2^Nat.card B := by
    have pos:0<2^Nat.card V := pow_pos (by decide) _
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp more

#print axioms lower_rank
end WellNestedWordProblem.SurfaceGraph.Count.Seams
