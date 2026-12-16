import HeadFiniteFibers

/-! A finite grammar with additive length and signed integer cost on productions,
encoded by ordinary binary derivation trees. -/

namespace WellNestedWordProblem.SurfaceMCFG
namespace Binary
open TreeAdjoiningLanguages.HeadFiniteFibers

structure Point where
  len : Nat
  cost : Int
  deriving DecidableEq, Repr

@[ext] theorem Point.ext {p q : Point} (h : p.len=q.len) (c : p.cost=q.cost) : p=q := by
  cases p; cases q; simp_all

def Point.zero : Point := ⟨0,0⟩
def Point.add (u v : Point) : Point := ⟨u.len+v.len,u.cost+v.cost⟩
def Point.mul (k : Nat) (u : Point) : Point := ⟨u.len*k,u.cost*k⟩
instance instAddPoint : Add Point := ⟨Point.add⟩
instance instOfNatPointOfNatNat : OfNat Point 0 := ⟨Point.zero⟩
@[simp] theorem Point.len_zero : (0 : Point).len=0 := rfl
@[simp] theorem Point.cost_zero : (0 : Point).cost=0 := rfl
@[simp] theorem Point.len_add (u v : Point) : (u+v).len=u.len+v.len := rfl
@[simp] theorem Point.cost_add (u v : Point) : (u+v).cost=u.cost+v.cost := rfl
@[simp] theorem Point.zero_add (u : Point) : 0+u=u := by ext <;> simp
@[simp] theorem Point.add_zero (u : Point) : u+0=u := by ext <;> simp
theorem Point.assoc (u v w : Point) : (u+v)+w=u+(v+w) := by ext <;> simp <;> omega
theorem Point.comm (u v : Point) : u+v=v+u := by ext <;> simp <;> omega

def sum : List Point→Point
  | [] => 0
  | x::xs => x+sum xs

structure Production (A : Type) where
  head : A
  children : List A
  point : Point

inductive Label (A : Type)
  | name (a : A)
  | seq (as : List A)
  | weight (p : Point)
  deriving DecidableEq

inductive Leaf (table : List (Production A)) : Label A→Prop
  | seq : Leaf table (.seq [])
  | weight (p : Production A) (mem : p∈table) : Leaf table (.weight p.point)

inductive Fork (table : List (Production A)) : Label A→Label A→Label A→Prop
  | rule (p : Production A) (mem : p∈table) : Fork table (.name p.head) (.weight p.point) (.seq p.children)
  | cons (a : A) (as : List A) : Fork table (.seq (a::as)) (.name a) (.seq as)

def rules (table : List (Production A)) : TreeAdjoiningLanguages.HeadFiniteFibers.Rules (Label A) where
  leaf n i j := Leaf table n ∧ i=0 ∧ j=0
  fork := Fork table
  small _ _ _ h := by rw [h.2.2]; decide

def emit : Label A→Point
  | .weight p => p
  | _ => 0

def value : Tree (Label A)→Point
  | .leaf n _ _ => emit n
  | .fork _ l r => value l + value r

def Generates (table : List (Production A)) (a : A) (p : Point) : Prop :=
  ∃t,Valid (rules table) t ∧ tag t=.name a ∧ value t=p

def Sequence (table : List (Production A)) (as : List A) (p : Point) : Prop :=
  ∃t,Valid (rules table) t ∧ tag t=.seq as ∧ value t=p

inductive Pairs (M : A→Point→Prop) : List A → List Point→Prop
  | nil : Pairs M [] []
  | cons : M a p→Pairs M as ps→Pairs M (a::as) (p::ps)

theorem make_sequence {table : List (Production A)} {as : List A} {ps : List Point}
    (matched : Pairs (Generates table) as ps) : Sequence table as (sum ps) := by
  induction matched with
  | nil => exact ⟨.leaf (.seq []) 0 0,⟨.seq,rfl,rfl⟩,rfl,rfl⟩
  | @cons a p as ps l _ ih =>
    obtain ⟨t,tv,tn,tw⟩ := l
    obtain ⟨s,sv,sn,sw⟩ := ih
    refine ⟨.fork (.seq (a::as)) t s,⟨?_,tv,sv⟩,rfl,?_⟩
    · change Fork table _ _ _
      rw [tn,sn]
      exact .cons a as
    · change value t+value s=p+sum ps
      rw [tw,sw]

theorem make_production {table : List (Production A)} {p : Production A} (mem : p∈table)
    {ps : List Point} (kids : Pairs (Generates table) p.children ps) :
    Generates table p.head (p.point+sum ps) := by
  obtain ⟨s,sv,sn,sw⟩ := make_sequence kids
  let t : Tree (Label A) := .leaf (.weight p.point) 0 0
  refine ⟨.fork (.name p.head) t s,⟨?_,⟨.weight p mem,rfl,rfl⟩,sv⟩,rfl,?_⟩
  · change Fork table _ (.weight p.point) _
    rw [sn]; exact .rule p mem
  · change p.point+value s=_
    rw [sw]

def Interpret (M : A→Point→Prop) : Label A→Point→Prop
  | .name a, p => M a p
  | .weight z, p => p=z
  | .seq as, p => ∃ ps,Pairs M as ps ∧ sum ps=p

theorem interpret {table : List (Production A)} (M : A→Point→Prop)
    (rule : ∀p∈table,∀ps,Pairs M p.children ps→M p.head (p.point+sum ps))
    (t : Tree (Label A)) (valid : Valid (rules table) t) :
    Interpret M (tag t) (value t) := by
  induction t with
  | leaf n a b =>
    have v := valid.1
    cases v with
    | seq => exact ⟨[],.nil,rfl⟩
    | weight => rfl
  | fork n t u ih jh =>
    have left := ih valid.2.1
    have right := jh valid.2.2
    generalize hl : tag t = l at left
    generalize hr : tag u = r at right
    have h : Fork table n l r := by rw [←hl,←hr]; exact valid.1
    cases h with
    | rule p mem =>
      obtain ⟨ps,matchKids,sz⟩ := right
      change M p.head (value t+value u)
      change value t=p.point at left
      rw [left,←sz]; exact rule p mem ps matchKids
    | cons a as =>
      obtain ⟨ps,matchKids,sz⟩ := right
      exact ⟨value t::ps,.cons left matchKids,congrArg (value t+·) sz⟩

theorem generated_interpret {table : List (Production A)} (M : A→Point→Prop)
    (rule : ∀p∈table,∀ps,Pairs M p.children ps→M p.head (p.point+sum ps))
    {a p} (h : Generates table a p) : M a p := by
  obtain ⟨t,v,tagged,rfl⟩ := h
  have i := interpret M rule t v
  rwa [tagged] at i

end Binary
end WellNestedWordProblem.SurfaceMCFG
