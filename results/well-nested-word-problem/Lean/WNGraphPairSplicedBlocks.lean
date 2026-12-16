import WNGraphPairMaximalCover
namespace WellNestedWordProblem.GraphPair
variable {T E:Type}

/-- Crossing one edge exchanges the outgoing flag of a turn with the
incoming flag of the next turn in the same boundary component. -/
def cross (next:Equiv.Perm T) : Flag T→Flag T
  | (t,true) => (next t,false)
  | (t,false) => (next.symm t,true)

@[simp] theorem cross_cross (next:Equiv.Perm T) (f:Flag T) : cross next (cross next f)=f := by
  rcases f with ⟨t,b⟩; cases b <;> simp [cross]

def turnGerm (next:Equiv.Perm T) (dir:T→Direction E) : Flag T→Direction E
  | (t,true) => dir t
  | (t,false) => opposite (dir (next.symm t))

@[simp] theorem cross_germ (next:Equiv.Perm T) (dir:T→Direction E) (f:Flag T) :
    turnGerm next dir (cross next f)=opposite (turnGerm next dir f) := by
  rcases f with ⟨t,b⟩; cases b <;> simp [cross,turnGerm]

abbrev Piece (next:Equiv.Perm T) (dir:T→Direction E) := {a:PieceCode T // ValidCode (turnGerm next dir) a}
abbrev active {next:Equiv.Perm T} {dir:T→Direction E} (a:Piece next dir) (f:Flag T) := f.1∈a.val.1
abbrev block {next:Equiv.Perm T} {dir:T→Direction E} (a:Piece next dir) (f:Flag T) := a.val.2 f

/-- Two split Whitehead graphs splice exactly when opposite labelled
flags are occupied together and determine the same partition on the
two ends. This retains all lifts of a germ. -/
structure BlockMatch {next:Equiv.Perm T} {dir:T→Direction E} (a:Piece next dir) (d:Direction E) (b:Piece next dir) : Prop where
  hits : ∀f,turnGerm next dir f=d → (active a f ↔ active b (cross next f))
  same : ∀f h,turnGerm next dir f=d → turnGerm next dir h=d → active a f → active a h →
    (block a f=block a h ↔ block b (cross next f)=block b (cross next h))

namespace BlockMatch
variable {next:Equiv.Perm T} {dir:T→Direction E} {a b:Piece next dir} {d:Direction E}

theorem compatible (m:BlockMatch a d b) : Compatible (fun p:Piece next dir=>p.val.1) next dir a d b := by
  intro t
  constructor
  · exact fun h=>m.hits (t,true) h
  · intro h
    simpa [cross,turnGerm,active] using m.hits (next t,false) (by simpa [turnGerm] using h)

theorem symm (m:BlockMatch a d b) : BlockMatch b (opposite d) a := by
  have op (f:Flag T) (hf:turnGerm next dir f=opposite d) : turnGerm next dir (cross next f)=d := by simp [hf]
  refine ⟨fun f h=>by simpa using (m.hits _ (op f h)).symm,?_⟩
  intro f h hf hh af ah
  have f' : active a (cross next f) := (m.hits _ (op f hf)).mpr (by simpa using af)
  have h' : active a (cross next h) := (m.hits _ (op h hh)).mpr (by simpa using ah)
  simpa using (m.same _ _ (op f hf) (op h hh) f' h').symm

abbrev Blocks (p:Piece next dir) (g:Direction E) := {v:CodeVertex p.val // turnGerm next dir v.val=g}

def mapped (m:BlockMatch a d b) (u:Blocks a d) : Blocks b (opposite d) :=
  let f := cross next u.val.val
  let hf := (m.hits _ u.property).mp u.val.property.1
  ⟨codeOwner b.property ⟨f,hf⟩,(b.property f hf).2.2.trans (by simp [f,u.property])⟩

private theorem roundtrip (m:BlockMatch a d b) (v:Blocks a d) :
    (m.symm.mapped (m.mapped v)).val.val=v.val.val := by
  let f := cross next v.val.val
  have af : active b f := (m.hits _ v.property).mp v.val.property.1
  have hf : turnGerm next dir f=opposite d := by simp [f,v.property]
  obtain ⟨af',fix,eq⟩ := b.property f af
  have pair := (m.symm.same (block b f) f (eq.trans hf) hf af' af).mp fix
  change block a (cross next (block b f))=v.val.val
  exact pair.trans (by simp [f]; exact v.val.property.2)

/-- The flags over a whole edge determine a genuine bijection on its
upstairs edge germs, even when a target germ has many lifts. -/
def blocks (m:BlockMatch a d b) : Blocks a d ≃ Blocks b (opposite d) where
  toFun := m.mapped
  invFun := fun v=>⟨(m.symm.mapped v).val,by simpa using (m.symm.mapped v).property⟩
  left_inv := fun u=>Subtype.ext (Subtype.ext (roundtrip m u))
  right_inv := fun v=>Subtype.ext (Subtype.ext (roundtrip m.symm v))

theorem blocks_on_flag (m:BlockMatch a d b) (f:Flag T) (hf:active a f) (gd:turnGerm next dir f=d) :
    (m.blocks ⟨codeOwner a.property ⟨f,hf⟩,(a.property f hf).2.2.trans gd⟩).val.val=block b (cross next f) := by
  exact (m.same (block a f) f ((a.property f hf).2.2.trans gd) gd
    (a.property f hf).1 hf).mp (a.property f hf).2.1

end BlockMatch
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.BlockMatch.blocks_on_flag
