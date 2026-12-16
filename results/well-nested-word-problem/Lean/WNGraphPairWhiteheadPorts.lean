import WNGraphPairFinitePieces
namespace WellNestedWordProblem.GraphPair
open Set
variable {S A E T:Type}

abbrev Direction (E:Type) := E×Bool
def opposite (d:Direction E) : Direction E := (d.1,!d.2)
@[simp] theorem opposite_twice (d:Direction E) : opposite (opposite d)=d := by rcases d with ⟨a,b⟩; cases b <;> rfl

/-- The two germs of a turn are its departing oriented edge and the
reverse of the arriving oriented edge. Turns retain distinct labels
even when the same word traverses a base edge many times. -/
def Socket (used:A→Finset T) (next:Equiv.Perm T) (dir:T→Direction E) (a:A) (d:Direction E) :=
  ∃t:T,(t∈used a ∧ dir t=d) ∨ (next t∈used a ∧ opposite (dir t)=d)

def Compatible (used:A→Finset T) (next:Equiv.Perm T) (dir:T→Direction E) (a:A) (d:Direction E) (b:A) :=
  ∀t:T,(dir t=d → (t∈used a ↔ next t∈used b)) ∧ (opposite (dir t)=d → (next t∈used a ↔ t∈used b))

structure Pattern (S A E T:Type) where
  used : A→Finset T
  next : Equiv.Perm T
  dir : T→Direction E
  core : S→A
  neighbor : S→Direction E→A
  splice : ∀s d,Socket used next dir (core s) d → Compatible used next dir (core s) d (neighbor s d)

namespace Pattern
variable (B:Pattern S A E T)

def pair (s:S) (e:E) : Bool→A×A
  | true => (B.core s,B.neighbor s (e,true))
  | false => (B.neighbor s (e,false),B.core s)

noncomputable def multiplicity (b:Bool) (s:S) (i:E×(A×A)) : Nat := open Classical in
  if Socket B.used B.next B.dir (B.core s) (i.1,b) ∧ i.2=B.pair s i.1 b then 1 else 0

noncomputable def table : Stars S (E×(A×A)) T := open Classical in
  ⟨B.multiplicity true,B.multiplicity false,fun s t=>if t∈B.used (B.core s) then 1 else 0⟩

abbrev Darts (x:S→ℕ) (e:E) (b:Bool) := Σj:A×A,Incidences x (fun s=>B.multiplicity b s (e,j))
abbrev Sockets (x:S→ℕ) (e:E) (b:Bool) := {v:Vertices x // Socket B.used B.next B.dir (B.core v.1) (e,b)}

theorem present (b:Bool) (s:S) (e:E) (j:A×A) (h:Fin (B.multiplicity b s (e,j))) :
    Socket B.used B.next B.dir (B.core s) (e,b) ∧ j=B.pair s e b := by
  classical
  by_contra bad
  have k:=h.isLt
  simp [multiplicity,bad] at k

noncomputable def germs (x:S→ℕ) (e:E) (b:Bool) : B.Darts x e b ≃ B.Sockets x e b where
  toFun h := ⟨origin h.2,(B.present b h.2.1 e h.1 h.2.2.2).1⟩
  invFun v := ⟨B.pair v.val.1 e b,⟨v.val.1,v.val.2,⟨0,by
    classical
    simp [multiplicity,v.property]⟩⟩⟩
  right_inv := by rintro ⟨⟨s,k⟩,h⟩; rfl
  left_inv := by
    rintro ⟨j,s,k,f⟩
    obtain ⟨port,eq⟩ := B.present b s e j f
    subst j
    have size : B.multiplicity b s (e,B.pair s e b)=1 := by
      classical
      simp [multiplicity,port]
    obtain ⟨n,hn⟩ := f
    change n<B.multiplicity b s (e,B.pair s e b) at hn
    obtain rfl : n=0 := by omega
    rfl

noncomputable def across {x:S→ℕ} (g:Gluing B.table x) (e:E) : B.Sockets x e true ≃ B.Sockets x e false :=
  (B.germs x e true).symm.trans ((Equiv.sigmaCongrRight (fun j=>g.matchEdge (e,j))).trans (B.germs x e false))

theorem across_labels {x:S→ℕ} (g:Gluing B.table x) (e:E) (u:B.Sockets x e true) :
    B.pair u.val.1 e true=B.pair ((B.across g e) u).val.1 e false := by
  let j := B.pair u.val.1 e true
  let h := ((B.germs x e true).symm u).2
  let v := g.matchEdge (e,j) h
  exact (B.present false v.1 e j v.2.2).2

end Pattern
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.Pattern.across_labels
