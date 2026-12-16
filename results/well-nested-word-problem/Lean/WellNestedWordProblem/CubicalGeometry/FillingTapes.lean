import WellNestedWordProblem.CubicalGeometry.FillingNormalWords

/-! A cut tree for a punctured filling diagram. Between successive
attachments a boundary records actual letters. Crossing a cut reads
its group element on entering and the inverse on returning, so the
developed boundary is evaluated directly in the unfilled group. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

inductive Letter (P : I → Subgroup G)
  | ordinary (g : G)
  | peripheral (i : I) (h : P i)

def Letter.value : Letter P → G
  | .ordinary g => g
  | .peripheral _ h => h.val

def read (w : List (Letter P)) := (w.map Letter.value).prod
@[simp] theorem read_append (w v : List (Letter P)) : read (w++v)=read w*read v := by simp [read]
@[simp] theorem read_cons (a : Letter P) (w : List (Letter P)) : read (a::w)=a.value*read w := rfl
@[simp] theorem read_nil : read ([] : List (Letter P))=1 := rfl

def Boundary (N : (i : I) → Subgroup (P i)) (i : I) (w : List (Letter P)) := 
  ∃ t : List (P i), w=t.map (Letter.peripheral i) ∧ t.prod∈N i

inductive Tape (P : I → Subgroup G)
  | nil
  | write (a : Letter P) (rest : Tape P)
  | graft (g : G) (i : I) (inner rest : Tape P)

namespace Tape
def outer : Tape P → List (Letter P)
  | .nil => []
  | .write a r => a::r.outer
  | .graft _ _ _ r => r.outer

def walk : Tape P → G
  | .nil => 1
  | .write a r => a.value*r.walk
  | .graft t _ b r => (t*b.walk*t⁻¹)*r.walk

def holes : Tape P → Nat
  | .nil => 0
  | .write _ r => r.holes
  | .graft _ _ b r => b.holes+1+r.holes

def cost (length_ : G → Nat) : Tape P → Nat
  | .nil => 0
  | .write _ r => r.cost length_
  | .graft t _ b r => length_ t+b.cost length_+r.cost length_

def Good (N : (i : I) → Subgroup (P i)) : Tape P → Prop
  | .nil => True
  | .write _ r => r.Good N
  | .graft _ i b r => b.Good N ∧ Boundary N i b.outer ∧ r.Good N

def join : Tape P → Tape P → Tape P
  | .nil,s => s
  | .write a r,s => .write a (r.join s)
  | .graft t i b r,s => .graft t i b (r.join s)

@[simp] theorem outer_join (a b : Tape P) : (a.join b).outer=a.outer++b.outer := by
  induction a with
  | nil => rfl
  | write _ _ ih => simp [join,outer,ih]
  | graft _ _ _ _ _ ih => exact ih

@[simp] theorem walk_join (a b : Tape P) : (a.join b).walk=a.walk*b.walk := by
  induction a with
  | nil => simp [join,walk]
  | write _ _ ih => simp [join,walk,ih,mul_assoc]
  | graft _ _ _ _ _ ih => simp [join,walk,ih,mul_assoc]

@[simp] theorem holes_join (a b : Tape P) : (a.join b).holes=a.holes+b.holes := by
  induction a with
  | nil => simp [join,holes]
  | write _ _ ih => exact ih
  | graft _ _ _ _ _ ih => simp [join,holes,ih,Nat.add_assoc]

@[simp] theorem cost_join (d : G → Nat) (a b : Tape P) : (a.join b).cost d=a.cost d + b.cost d := by
  induction a with
  | nil => simp [join,cost]
  | write _ _ ih => exact ih
  | graft _ _ _ _ _ ih => simp [join,cost,ih,Nat.add_assoc]

@[simp] theorem good_join (a b : Tape P) : (a.join b).Good N ↔ a.Good N ∧ b.Good N := by
  induction a with
  | nil => simp [join,Good]
  | write _ _ ih => exact ih
  | graft _ _ _ _ _ ih => simp [join,Good,ih,and_assoc]

def text (w : List (Letter P)) : Tape P := w.foldr write .nil
@[simp] theorem outer_text (w : List (Letter P)) : (text w).outer=w := by
  induction w with | nil => rfl | cons _ _ ih => simp [text,outer] at *; exact ih
@[simp] theorem walk_text (w : List (Letter P)) : (text w).walk=read w := by
  induction w with | nil => rfl | cons _ _ ih => simp [text,walk] at *; exact ih
@[simp] theorem good_text (w : List (Letter P)) : (text w).Good N := by
  induction w with | nil => trivial | cons _ _ ih => exact ih
@[simp] theorem holes_text (w : List (Letter P)) : (text w).holes=0 := by
  induction w with | nil => rfl | cons _ _ ih => exact ih

def star : List (Hole P N) → Tape P
  | [] => .nil
  | h::s => .graft h.r h.i (.write (.peripheral h.i h.h.val) .nil) (star s)

theorem star_data (s : List (Hole P N)) : (star s).outer=[] ∧ (star s).walk=product s ∧
    (star s).Good N ∧ (star s).holes=s.length := by
  induction s with
  | nil => exact ⟨rfl,rfl,trivial,rfl⟩
  | cons a s ih =>
    refine ⟨ih.1,?_,⟨trivial,⟨[a.h.val],rfl,by simpa using a.h.property⟩,ih.2.2.1⟩,?_⟩
    · simp [star,walk,Letter.value,product_cons,Hole.effect,ih.2.1]
    · simp [star,holes,ih.2.2.2,Nat.add_comm]

/-- Move top-level letters outside the cuts, retaining all child holes
as siblings and rebasing their conjugators along the old boundary. -/
def detach (p : G) : Tape P → Tape P
  | .nil => .nil
  | .write a r => r.detach (p*a.value)
  | .graft t i b r => .graft (p*t) i b (r.detach p)

theorem detach_data (p : G) (s : Tape P) : (s.detach p).outer=[] ∧
    (s.detach p).walk=p*s.walk*(read s.outer)⁻¹*p⁻¹ ∧
    ((s.detach p).Good N ↔ s.Good N) ∧ (s.detach p).holes=s.holes := by
  induction s generalizing p with
  | nil => simp [detach,outer,walk,holes]
  | write a r ih =>
    obtain ⟨out,travel,good,n⟩ := ih (p*a.value)
    refine ⟨out,?_,good,n⟩
    change (r.detach (p*a.value)).walk = _
    rw [travel]; simp [walk,outer,mul_assoc]
  | graft t i b r _ ih =>
    obtain ⟨out,travel,good,n⟩ := ih p
    refine ⟨out,?_,?_,?_⟩
    · simp [detach,walk,outer,travel,mul_assoc]
    · simp only [detach,Good,good]
    · simp [detach,holes,n]

end Tape
#print axioms Tape.detach_data
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
