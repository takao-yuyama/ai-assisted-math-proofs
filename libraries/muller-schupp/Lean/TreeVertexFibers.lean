import GroupTree
import FreeActionTwist

/-! A common finite fiber above every vertex of a tree with finitely many
vertex orbits and finite stabilizers. A stabilizer acts by left translation
on its own coordinate in the product of representative stabilizers. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V F : Type} [GroupLaw G] {t : Rooted V}

structure VertexFiber (a : Action G V t) (F : Type) where
  move : G → V → F → F
  unit : ∀ v x, move 𝟙 v x=x
  mul : ∀ g h v x, move (g ⋆ h) v x=move g (a.act h v) (move h v x)
  free : ∀ g v x, a.act g v=v → move g v x=x → g=𝟙

variable (a : Action G V t)
def Action.orbit : Setoid V where
  r v w := ∃ g, a.act g v=w
  iseqv := {
    refl v := ⟨𝟙,a.unit _⟩
    symm := by rintro v w ⟨g,rfl⟩; exact ⟨ι g,by rw [← a.mul,GroupLaw.inv_mul,a.unit]⟩
    trans := by rintro v w z ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨h⋆g,a.mul ..⟩ }

def finiteTuples {X : Type} : (n : Nat) → (Fin n → List X) → List (Fin n → X)
  | 0, _ => [Fin.elim0]
  | n+1, pool => (pool 0).flatMap fun x =>
      (finiteTuples n (fun i => pool i.succ)).map (fun xs => Fin.cases x xs)

theorem tuples_cover {X : Type} {n : Nat} (pool : Fin n → List X)
    (f : Fin n → X) (ok : ∀ i, f i∈pool i) : f∈finiteTuples n pool := by
  induction n with
  | zero =>
    have eq : f=Fin.elim0 := funext fun i => i.elim0
    simp [finiteTuples,eq]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,ok _,List.mem_map.mpr ⟨fun i => f i.succ,ih _ _ (fun i => ok i.succ),?_⟩⟩
    funext i; cases i using Fin.cases <;> rfl

theorem finite_vertex_fiber (orbits : FiniteOrbits a) (finite : FiniteStabilizers a) :
    ∃ (F : Type) (colors : List F), (∀ f, f∈colors) ∧ Nonempty F ∧ Nonempty (VertexFiber a F) := by
  classical
  obtain ⟨vs,represents⟩ := orbits
  let I := Fin vs.length
  let base (i : I) := vs.get i
  let cls (v : V) := Quotient.mk a.orbit v
  have named (q : Quotient a.orbit) : ∃ i : I, cls (base i)=q := by
    induction q using Quotient.inductionOn with
    | _ v =>
      obtain ⟨r,hr,g,eq⟩ := represents v
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      exact ⟨i,Quotient.sound (show a.orbit.r (base i) v from ⟨g,by simpa only [base,hi] using eq⟩)⟩
  let slot (v : V) : I := Classical.choose (named (cls v))
  have slot_act (g : G) (v : V) : slot (a.act g v)=slot v := by
    have ce : cls (a.act g v)=cls v := (Quotient.sound (show a.orbit.r v (a.act g v) from ⟨g,rfl⟩)).symm
    exact congrArg (fun q => Classical.choose (named q)) ce
  have dir (v : V) : ∃ g, a.act g (base (slot v))=v := Quotient.exact (Classical.choose_spec (named (cls v)))
  let lift v := Classical.choose (dir v)
  have reaches v : a.act (lift v) (base (slot v))=v := Classical.choose_spec (dir v)
  let c (g : G) (v : V) := ι (lift (a.act g v)) ⋆ (g ⋆ lift v)
  have fixes g v : a.act (c g v) (base (slot v))=base (slot v) := by
    simp only [c,a.mul,reaches]
    have e := congrArg (a.act (ι (lift (a.act g v)))) (reaches (a.act g v)).symm
    simpa only [← a.mul,GroupLaw.inv_mul,a.unit,slot_act] using e
  have c_one v : c 𝟙 v=𝟙 := by simp [c,a.unit]
  have c_mul g h v : c (g⋆h) v=c g (a.act h v) ⋆ c h v := by
    simp [c,a.mul,GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left']
  let valid (f : I → G) := ∀ i, a.act (f i) (base i)=base i
  let F := {f : I → G // valid f}
  let move (g : G) (v : V) (f : F) : F := ⟨fun i => if i=slot v then c g v ⋆ f.val i else f.val i,by
    intro i
    by_cases eq : i=slot v
    · subst i; simpa only [ite_true,a.mul,show a.act (f.val (slot v)) (base (slot v))=base (slot v) from f.property _] using fixes g v
    · simpa only [ite_eq_right eq] using f.property i⟩
  let system : VertexFiber a F := {
    move := move
    unit := by intro v f; apply Subtype.ext; funext i; simp [move,c_one]
    mul := by
      intro g h v f; apply Subtype.ext; funext i
      by_cases eq : i=slot v <;> simp [move,slot_act,eq,c_mul,GroupLaw.assoc]
    free := by
      intro g v f fixed same
      have h := congrArg (fun y : F => y.val (slot v)) same
      change (if slot v = slot v then c g v ⋆ f.val (slot v) else f.val (slot v))=f.val (slot v) at h
      simp only [ite_true] at h
      have unit := congrArg (fun h => h ⋆ ι (f.val (slot v))) h
      simp only [GroupLaw.assoc,GroupLaw.mul_inv,GroupLaw.mul_one,c,fixed] at unit
      have recover := congrArg (fun h => lift v ⋆ (h ⋆ ι (lift v))) unit
      simpa [GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left'] using recover }
  let pool (i : I) := Classical.choose (finite (base i))
  let colors := (finiteTuples _ pool).filterMap (fun f => if h : valid f then some (⟨f,h⟩ : F) else none)
  refine ⟨F,colors,?_,⟨⟨fun _ => 𝟙,fun i => a.unit (base i)⟩⟩,⟨system⟩⟩
  intro f
  apply List.mem_filterMap.mpr
  refine ⟨f.val,tuples_cover pool _ (fun i => Classical.choose_spec (finite (base i)) _ (f.property i)),?_⟩
  simp only [dite_eq_left f.property,Option.some.injEq]
  rfl

end MullerSchupp.GroupTree
