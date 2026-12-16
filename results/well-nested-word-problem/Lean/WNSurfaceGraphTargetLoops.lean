import WNSurfaceGraphCyclicRead
import WNGraphPairCyclicTags
import WNSurfaceGraphTwistedLetters
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon Function
variable {T U H I E:Type} [Group H]

def rowsStep (s:Equiv.Perm T) : Equiv.Perm (T×Bool) where
  toFun | (q,true)=>(s q,true) | (q,false)=>(s.symm q,false)
  invFun | (q,true)=>(s.symm q,true) | (q,false)=>(s q,false)
  left_inv := by rintro ⟨t,b⟩; cases b <;> simp
  right_inv := by rintro ⟨t,b⟩; cases b <;> simp

def aroundRow (n:ℕ) (b:Bool) : Equiv.Perm (Fin n) := if b then finRotate _ else (finRotate _).symm
def rowAt (w:Multiword I E) (j:I) (b:Bool) (i:Fin (w j).length) : Tag w×Bool := (⟨j,i⟩,b)
def targetLabel (w:Multiword I E) (p:Tag w×Bool) : Lit E := turnGerm (cyclicNext w) (cyclicDir w) p

theorem down_step (w:Multiword I E) (j:I) (b:Bool) :
    Semiconj (rowAt w j b) (aroundRow (w j).length b) (rowsStep (cyclicNext w)) := by
  intro i; cases b <;> rfl

theorem fixed_reverse (s:Equiv.Perm T) (i:T) (k:ℕ) : s.symm^[k] i=i ↔ s^[k] i=i := by
  rw [Equiv.Perm.iterate_eq_pow (s.symm:Equiv.Perm T),s.iterate_eq_pow]
  change (s⁻¹^k) i=i ↔ _
  rw [inv_pow]; change (s^k).symm i=i ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

theorem target_period (w:Multiword I E) (j:I) (b:Bool) (i:Fin (w j).length) :
    minimalPeriod (rowsStep (cyclicNext w)) (rowAt w j b i)=(w j).length := by
  let _ : NeZero (w j).length := i.neZero
  let s:=rowsStep (cyclicNext w)
  let f:=rowAt w j b
  have inj:Function.Injective f := by intro z z' h; exact eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
  have per (k:ℕ) : IsPeriodicPt s k (f i) ↔ (w j).length∣k := by
    change s^[k] (f i)=f i ↔ _
    rw [←(down_step w j b).iterate_right k i,inj.eq_iff]
    cases b with
    | true=>exact rotate_closed _ k i
    | false=>exact (fixed_reverse _ i k).trans (rotate_closed _ k i)
  exact Nat.dvd_antisymm ((per (w j).length).mpr dvd_rfl).minimalPeriod_dvd
    ((per _).mp (isPeriodicPt_minimalPeriod ..))

theorem target_read (w:Multiword I E) (f:E→H) (j:I) (b:Bool) (i:Fin (w j).length) :
    Conjugate (read (rowsStep (cyclicNext w)) (fun t=>lit f (targetLabel w t))
      (rowAt w j b i) (w j).length) (signed b (value f (w j))) := by
  let n:=(w j).length
  let _ : NeZero n := i.neZero
  let r:=rowsStep (cyclicNext w)
  let a:=fun t=>lit f (targetLabel w t)
  let h:=rowAt w j b
  have descend (k:ℕ) (z:Fin n) : read r a (h z) k=read (aroundRow n b) (a∘h) z k := by
    induction k generalizing z with
    | zero=>rfl
    | succ k ih=>rw [read,read,←(down_step w j b z),ih]; rfl
  let letters:=fun k:Fin n=>lit f ((w j).get k)
  have arr : (List.ofFn letters).prod=value f (w j) := by
    change (List.ofFn (lit f ∘ (w j).get)).prod=_
    rw [←List.map_ofFn,List.ofFn_get]; rfl
  rw [descend,←arr]
  cases b with
  | true=>exact read_rotate n letters i
  | false=>
    have same:a∘rowAt w j false=(fun z=>(letters ((finRotate n).symm z))⁻¹) := by
      funext z; exact lit_flip _ _
    change Conjugate (read (finRotate n).symm (a∘rowAt w j false) i n) _
    rw [same]; exact read_reverse n letters i

#print axioms target_read
end WellNestedWordProblem.SurfaceGraph.Ribbon
