import WNSurfaceGraphSeams
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {P B C:Type} [Finite P] [Finite B] (site:P→C) (tag:B→P)

abbrev Ports (c:C) := {p:P // site p=c}
abbrev Ends (p:P) := {b:B // tag b=p}
noncomputable def depth (c:C) := Nat.card (Ports site c)

private noncomputable def turn (c:C) : Equiv.Perm (Ports site c) := by
  let _:=Fintype.ofFinite (Ports site c)
  let e:=Fintype.equivFin (Ports site c)
  exact e.trans ((finRotate _).trans e.symm)

private theorem changes (c:C) (two:2≤depth site c) (p:Ports site c) : turn site c p≠p := by
  let _:=Fintype.ofFinite (Ports site c)
  let e:=Fintype.equivFin (Ports site c)
  have size:2≤Fintype.card (Ports site c) := by simpa [depth,Nat.card_eq_fintype_card] using two
  intro eq
  have rot:finRotate _ (e p)=e p := by simpa [turn,e] using congrArg e eq
  have away (n:ℕ) (h:2≤n) (i:Fin n) : finRotate _ i≠i := by
    match n with
    | 0 | 1=>omega
    | n+2=>
      by_cases last:i=Fin.last (n+1)
      · subst i; rw [finRotate_last]; intro e; have h:=congrArg Fin.val e; simp at h
      · intro e; have a:=coe_finRotate_of_ne_last last; rw [e] at a; omega
  exact away _ size _ rot

/-- Rotate through the distinct original incidences at each circle,
preserving the sheet number within every incidence fiber. -/
theorem rotate_ports (two:∀c,2≤depth site c)
    (balance:∀p q:P,site p=site q→Nat.card (Ends tag p)=Nat.card (Ends tag q)) :
    ∃r:Equiv.Perm B,∀b,site (tag (r b))=site (tag b) ∧ tag (r b)≠tag b := by
  classical
  let pair:(Σc,Ports site c) ≃ P:=Equiv.sigmaFiberEquiv site
  let a:Equiv.Perm P:=pair.symm.trans ((Equiv.sigmaCongrRight (turn site)).trans pair)
  have loc (p:P) : site (a p)=site p := (turn site (site p) ⟨p,rfl⟩).property
  have ne (p:P) : a p≠p := fun h=>changes site (site p) (two _) ⟨p,rfl⟩ (Subtype.ext h)
  let match_ (p:P) : Ends tag p ≃ Ends tag (a p) := (Finite.card_eq.mp (balance _ _ (loc p).symm)).some
  let fiber := Equiv.sigmaFiberEquiv tag
  let r:=fiber.symm.trans ((Equiv.sigmaCongr a match_).trans fiber)
  have name (b:B) : tag (r b)=a (tag b) := (match_ (tag b) ⟨b,rfl⟩).property
  exact ⟨r,fun b=>⟨(congrArg site (name b)).trans (loc _),fun e=>ne _ ((name b).symm.trans e)⟩⟩

variable {I:Type} {J:I→Type}
abbrev AllEnds (J:I→Type) := Σi,J i

/-- Each boundary is duplicated with both orientations. The positive
side of seam b uses b itself and the negative side uses the rotated
incidence. The independent orientation choices of each piece can be
recovered from the second coordinate. -/
def pairing (r:Equiv.Perm B) (sign:B→Bool) : B×Bool ≃ B×Bool where
  toFun p:=if p.2 then (p.1,sign p.1) else (r p.1,!(sign (r p.1)))
  invFun q:=if q.2==sign q.1 then (q.1,true) else (r.symm q.1,false)
  left_inv := by rintro ⟨b,t⟩; cases t <;> simp
  right_inv := by
    rintro ⟨b,t⟩
    by_cases h:t=sign b
    · simp [h]
    · have neq:t=!(sign b) := by cases t <;> cases z:sign b <;> simp_all
      simp [h,neq]

def pieces : AllEnds J × Bool ≃ (v:I×Bool) × J v.1 where
  toFun | (⟨i,j⟩,s)=>⟨(i,s),j⟩
  invFun | ⟨(i,s),j⟩=>(⟨i,j⟩,s)
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def matched (r:Equiv.Perm (AllEnds J)) (sign:AllEnds J→Bool) :
    AllEnds J×Bool ≃ (v:I×Bool) × J v.1 := (pairing r sign).trans pieces

#print axioms rotate_ports
end WellNestedWordProblem.SurfaceGraph.Seam
