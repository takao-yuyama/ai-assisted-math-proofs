import WNGraphPairLiftedLinks
import Mathlib.Logic.Equiv.Bool
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
variable {T E:Type}
abbrev Darts (E:Type) := E⊕E

structure Turns (T E:Type) where
  next : Equiv.Perm T
  dart : T→Bool→Darts E
  follows : ∀t,(dart t true).swap=dart (next t) false

/-- Orienting each circular link selects an incoming and an outgoing end
of every turn, once each at every edge germ. -/
structure OrientedLinks (C:Turns T E) where
  choose : T→Bool
  first : Function.Bijective (fun t=>C.dart t (choose t))
  second : Function.Bijective (fun t=>C.dart t (!(choose t)))

def pick (s b:Bool) := if s then b else !b
theorem pick_self (s b:Bool) : pick (pick s b == b) b=pick s b := by cases s <;> cases b <;> rfl

def colorCode (c:T→Bool) : T×Bool ≃ Bool×T where
  toFun p:=(p.2==c p.1,p.1)
  invFun q:=(q.2,pick q.1 (c q.2))
  left_inv := by rintro ⟨t,b⟩; cases h:c t <;> cases b <;> simp [h,pick]
  right_inv := by rintro ⟨s,t⟩; cases h:c t <;> cases s <;> simp [h,pick]

noncomputable def sockets (C:Turns T E) (o:OrientedLinks C) (s:Bool) : T ≃ Darts E :=
  Equiv.ofBijective (fun t=>C.dart t (pick s (o.choose t))) (by cases s; exact o.second; exact o.first)

noncomputable def departing (C:Turns T E) (o:OrientedLinks C) : T×Bool ≃ Darts E×Bool where
  toFun p := (C.dart p.1 p.2,p.2==o.choose p.1)
  invFun q := (colorCode o.choose).symm (q.2,(sockets C o q.2).symm q.1)
  left_inv := by
    rintro ⟨t,b⟩; let s:=b==o.choose t
    have eq: sockets C o s t=C.dart t b := by
      change C.dart t (pick (b==o.choose t) (o.choose t))=_
      cases b <;> cases h:o.choose t <;> rfl
    change (colorCode o.choose).symm (s,(sockets C o s).symm (C.dart t b))=_
    rw [←eq,Equiv.symm_apply_apply]; exact (colorCode o.choose).symm_apply_apply (t,b)
  right_inv := by
    rintro ⟨d,s⟩
    let t:=(sockets C o s).symm d
    change (C.dart t (pick s (o.choose t)),pick s (o.choose t)==o.choose t)=(d,s)
    refine Prod.ext ((sockets C o s).apply_symm_apply d) ?_
    cases s <;> cases h:o.choose t <;> rfl

def advance (C:Turns T E) (p:T×Bool) := (if p.2 then C.next p.1 else C.next.symm p.1,p.2)
def crossFlag (C:Turns T E) (p:T×Bool) := ((advance C p).1,!p.2)
def crossPerm (C:Turns T E) : Equiv.Perm (T×Bool) := Equiv.mk (crossFlag C) (crossFlag C)
  (by rintro ⟨t,b⟩; cases b <;> simp [crossFlag,advance]) (by rintro ⟨t,b⟩; cases b <;> simp [crossFlag,advance])

theorem other_end (C:Turns T E) (p:T×Bool) :
    C.dart (crossFlag C p).1 (crossFlag C p).2=(C.dart p.1 p.2).swap := by
  rcases p with ⟨t,b⟩; cases b with
  | true=>exact (C.follows t).symm
  | false=>have h:=C.follows (C.next.symm t)
           simpa [crossFlag,advance] using congrArg Sum.swap h

noncomputable def across (C:Turns T E) (o:OrientedLinks C) : Equiv.Perm (Darts E×Bool) :=
  (departing C o).symm.trans ((crossPerm C).trans (departing C o))

theorem across_first (C:Turns T E) (o:OrientedLinks C) (p:Darts E×Bool) : (across C o p).1=p.1.swap := by
  obtain ⟨q,rfl⟩:=(departing C o).surjective p
  simp only [across,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact other_end C q

theorem across_twice (C:Turns T E) (o:OrientedLinks C) (p:Darts E×Bool) : across C o (across C o p)=p := by
  obtain ⟨q,rfl⟩:=(departing C o).surjective p
  simp only [across,Equiv.trans_apply,Equiv.symm_apply_apply]
  change departing C o ((crossPerm C).symm (crossPerm C q))=_; simp

def reverseSheet (p:Darts E×Bool) : Darts E×Bool := (p.1,!p.2)

theorem across_switch (C:Turns T E) (o:OrientedLinks C) (p:Darts E×Bool) :
    across C o (reverseSheet p)=reverseSheet (across C o p) := by
  apply Prod.ext
  · exact (across_first C o _).trans (across_first C o p).symm
  · have different : (across C o (reverseSheet p)).2≠(across C o p).2 := by
      intro eq
      have full : across C o (reverseSheet p)=across C o p := Prod.ext ((across_first C o _).trans (across_first C o p).symm) eq
      have same:=congrArg Prod.snd ((across C o).injective full)
      change (!p.2)=p.2 at same; cases h:p.2 <;> simp [h] at same
    change _=!((across C o p).2)
    generalize a:(across C o (reverseSheet p)).2=x at *
    generalize b:(across C o p).2=y at *
    cases x <;> cases y <;> simp_all

/-- Reversal of an actual lifted edge commutes with changing sheets. -/
noncomputable def reverseDart (C:Turns T E) (o:OrientedLinks C) (p:Darts E×Bool) :=
  reverseSheet (across C o p)

theorem reversal (C:Turns T E) (o:OrientedLinks C) (p:Darts E×Bool) : reverseDart C o (reverseDart C o p)=p := by
  unfold reverseDart; rw [across_switch,across_twice]; simp [reverseSheet]

theorem joins (C:Turns T E) (o:OrientedLinks C) (p:T×Bool) :
    reverseDart C o (departing C o p)=(C.dart (advance C p).1 (!p.2),(departing C o (advance C p)).2) := by
  simp only [reverseDart,across,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (C.dart (advance C p).1 (!p.2),!((!p.2)==o.choose (advance C p).1))=_
  apply congrArg (fun b:Bool=>(C.dart (advance C p).1 (!p.2),b))
  change Bool.not ((!p.2)==o.choose (advance C p).1)=(p.2==o.choose (advance C p).1)
  exact (by decide : ∀ a b:Bool,Bool.not ((!a)==b)=(a==b)) _ _

#print axioms reversal
end WellNestedWordProblem.SurfaceGraph.Ribbon
