import WNPathCoefficients

/-! The monoid of actual normalized substitutions. Its shape map lands
in the finite slot monoid, and multiplication computes every gap
coefficient by the previously verified polynomial for binary composition. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape
variable {I G : Type} [Group G]

/-- A coefficient followed by a slot and the remainder, or a final coefficient. -/
inductive Raw (G I : Type)
  | last (c : G)
  | cons (c : G) (i : I) (r : Raw G I)

namespace Raw
def slots : Raw G I→List I | .last _ => [] | .cons _ i r => i::r.slots

def leftScale (c : G) : Raw G I→Raw G I
  | .last b => .last (c*b)
  | .cons b i r => .cons (c*b) i r

def append : Raw G I→Raw G I→Raw G I
  | .last c,b => b.leftScale c
  | .cons c i a,b => .cons c i (a.append b)

def substitute (B : I→Raw G I) : Raw G I→Raw G I
  | .last c => .last c
  | .cons c i r => ((B i).append (r.substitute B)).leftScale c

@[simp] theorem prefix_prefix (c d : G) (v : Raw G I) : (v.leftScale d).leftScale c=v.leftScale (c*d) := by
  cases v <;> simp [leftScale,mul_assoc]

@[simp] theorem prefix_one (v : Raw G I) : v.leftScale 1=v := by cases v <;> simp [leftScale]

@[simp] theorem append_prefix (v w : Raw G I) (c : G) : (v.leftScale c).append w=(v.append w).leftScale c := by
  cases v with
  | last d => exact (prefix_prefix c d w).symm
  | cons => rfl

@[simp] theorem append_unit (v : Raw G I) : v.append (.last 1)=v := by
  induction v <;> simp_all [append,leftScale]

theorem append_assoc (v w t : Raw G I) : (v.append w).append t=v.append (w.append t) := by
  induction v <;> simp_all [append]

@[simp] theorem subst_prefix (B : I→Raw G I) (v : Raw G I) (c : G) :
    (v.leftScale c).substitute B=(v.substitute B).leftScale c := by
  cases v with
  | last => rfl
  | cons d i r => exact (prefix_prefix c d _).symm

theorem subst_append (B : I→Raw G I) (v w : Raw G I) :
    (v.append w).substitute B=(v.substitute B).append (w.substitute B) := by
  induction v <;> simp_all [append,substitute,append_assoc]

theorem subst_assoc (A B : I→Raw G I) (v : Raw G I) :
    (v.substitute A).substitute B=v.substitute (fun i => (A i).substitute B) := by
  induction v <;> simp_all [substitute,subst_append]

@[simp] theorem slots_prefix (c : G) (v : Raw G I) : (v.leftScale c).slots=v.slots := by cases v <;> rfl

@[simp] theorem slots_append (v w : Raw G I) : (v.append w).slots=v.slots++w.slots := by
  induction v <;> simp_all [append,slots]

@[simp] theorem slots_subst (B : I→Raw G I) (v : Raw G I) :
    (v.substitute B).slots=v.slots.flatMap (fun i => (B i).slots) := by
  induction v <;> simp_all [substitute,slots]

def typed : (r : Raw G I)→Row G r.slots
  | .last c => .endRow c
  | .cons c _ r => .next c r.typed

end Raw

def Row.raw {v : List I} : Row G v→Raw G I
  | .endRow c => .last c
  | @Row.next _ _ i _ c r => .cons c i r.raw

omit [Group G] in
@[simp] theorem raw_typed (r : Raw G I) : r.typed.raw=r := by induction r <;> simp_all [Raw.typed,Row.raw]

omit [Group G] in
@[simp] theorem raw_slots {v : List I} (p : Row G v) : p.raw.slots=v := by
  induction p <;> simp_all [Row.raw,Raw.slots]

@[simp] theorem raw_lead {v : List I} (p : Row G v) (c : G) :
    (lead (·*·) c p).raw=p.raw.leftScale c := by cases p <;> rfl

@[simp] theorem raw_join {u v : List I} (p : Row G u) (q : Row G v) :
    (join (·*·) p q).raw=p.raw.append q.raw := by induction p <;> simp_all [join,Row.raw,Raw.append]

@[simp] theorem raw_subst {u : List I} {s : I→List I} (q : ∀i,Row G (s i)) (p : Row G u) :
    (subst (·*·) q p).raw=p.raw.substitute (fun i => (q i).raw) := by
  induction p <;> simp_all [subst,Row.raw,Raw.substitute]

structure Linear (G I : Type) where
  row : I→Raw G I
  linear (l : List I) : l.Nodup → (l.flatMap (fun i => (row i).slots)).Nodup

namespace Linear
omit [Group G] in
@[ext] theorem ext {a b : Linear G I} (h : ∀i,a.row i=b.row i) : a=b := by
  cases a; cases b; congr; exact funext h

def shape (a : Linear G I) : Shape I := ⟨fun i => (a.row i).slots,a.linear⟩

def var (i : I) : Raw G I := .cons 1 i (.last 1)

instance instMonoid : Monoid (Linear G I) where
  one := ⟨var,by simp [var,Raw.slots]⟩
  mul a b := ⟨fun i => (a.row i).substitute b.row,by
    intro l hl
    simpa only [Raw.slots_subst,←List.flatMap_assoc] using b.linear _ (a.linear l hl)⟩
  one_mul a := ext (fun i => by
    change ((a.row i).append (.last 1)).leftScale 1=a.row i
    rw [Raw.prefix_one,Raw.append_unit])
  mul_one a := ext (fun i => by
    change (a.row i).substitute var=a.row i
    induction a.row i with
    | last => rfl
    | cons c j r ih =>
      change Raw.cons (c*1) j ((r.substitute var).leftScale 1)=Raw.cons c j r
      rw [mul_one,Raw.prefix_one,ih])
  mul_assoc a b c := ext (fun i => Raw.subst_assoc ..)

def shapeHom : Linear G I→*Shape I where
  toFun := shape
  map_one' := Shape.ext (fun _ => rfl)
  map_mul' a b := Shape.ext (fun i => Raw.slots_subst b.row (a.row i))

def fromTuple (s : Shape I) (x : Gaps s.slots→G) : Linear G I where
  row i := (tab (s.slots i) (fun k => x ⟨i,k⟩)).raw
  linear l hl := by simpa only [raw_slots] using s.linear l hl

omit [Group G] in
theorem shape_fromTuple (s : Shape I) (x : Gaps s.slots→G) : (fromTuple s x).shape=s :=
  Shape.ext (fun _ => raw_slots _)

theorem multiply (s t : Shape I) (x : Gaps s.slots→G) (y : Gaps t.slots→G) :
    fromTuple (s*t) (compose (·*·) x y)=fromTuple s x*fromTuple t y := by
  apply ext
  intro i
  change (tab ((s.slots i).flatMap t.slots) (subst (·*·) (fun j => tab (t.slots j) (fun k => y ⟨j,k⟩))
    (tab (s.slots i) (fun k => x ⟨i,k⟩))).get).raw=_
  rw [tab_get,raw_subst]
  rfl

def coeff (a : Linear G I) : Gaps a.shape.slots→G := fun ⟨i,k⟩ => (a.row i).typed.get k

omit [Group G] in
theorem reconstruct (a : Linear G I) : fromTuple a.shape a.coeff=a := by
  apply ext
  intro i
  change (tab (a.row i).slots (a.row i).typed.get).raw=a.row i
  rw [tab_get,raw_typed]

#print axioms multiply
#print axioms reconstruct
end Linear
end WellNestedWordProblem.PathCoefficients
