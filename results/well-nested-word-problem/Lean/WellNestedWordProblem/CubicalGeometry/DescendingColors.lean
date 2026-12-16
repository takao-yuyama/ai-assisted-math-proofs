import InvariantGraphColoring.InvariantMeasure

/-! Coloured walls remember the colours of all descending neighbours
recursively. For a palette of size k+1 every decreasing path has at
most k edges. These are the local equivalence classes for attaching
polyhedra in Agol, Definition 6.5. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring
open Classical Set
variable {V:Type} (N:V→Finset V) {p:ℕ}

def Same : ℕ → (V→Fin p) → (V→Fin p) → V → Prop
  | 0,c,d,v=>c v=d v
  | n+1,c,d,v=>c v=d v ∧ ∀w∈N v,c w<c v ∨ d w<d v → Same n c d w

theorem Same.color {n:ℕ} {c d:V→Fin p} {v:V} (h:Same N n c d v):c v=d v := by
  cases n with
  | zero=>exact h
  | succ n=>exact h.1

theorem same_equivalence (n:ℕ) (v:V) : Equivalence (fun c d:V→Fin p=>Same N n c d v) := by
  induction n generalizing v with
  | zero=>exact ⟨fun _=>rfl,Eq.symm,Eq.trans⟩
  | succ n ih=>
    constructor
    · intro c; exact ⟨rfl,fun w _ _=>(ih w).refl c⟩
    · intro c d h; exact ⟨h.1.symm,fun w hw lt_=>(ih w).symm (h.2 w hw lt_.symm)⟩
    · intro c d e cd de
      refine ⟨cd.1.trans de.1,?_⟩
      intro w hw he
      rcases he with cl|el
      · have l:=cd.2 w hw (Or.inl cl)
        have dl:d w<d v:=(l.color N) ▸ cd.1 ▸ cl
        exact (ih w).trans l (de.2 w hw (Or.inl dl))
      · have r:=de.2 w hw (Or.inr el)
        have dl:d w<d v:=(r.color N).symm ▸ de.1.symm ▸ el
        exact (ih w).trans (cd.2 w hw (Or.inr dl)) r

noncomputable def zone : ℕ→V→Finset V
  | 0,v=>{v}
  | t+1,v=>insert v ((N v).biUnion (zone t))

theorem agreement (n:ℕ) (c d:V→Fin p) (v:V) (h:∀w∈zone N n v,c w=d w) : Same N n c d v := by
  induction n generalizing v with
  | zero=>exact h v (Finset.mem_singleton_self v)
  | succ n ih=>
    refine ⟨h v (Finset.mem_insert_self ..),?_⟩
    intro w hw _; apply ih
    intro z hz; exact h z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w,hw,hz⟩))

def wallSetoid (n:ℕ) (v:V):Setoid (V→Fin p) := ⟨fun c d=>Same N n c d v,same_equivalence N n v⟩
abbrev WallType (n:ℕ) (v:V) (p:ℕ) := Quotient (wallSetoid (p:=p) N n v)
def wallType (n:ℕ) (v:V) (c:V→Fin p) : WallType N n v p := Quotient.mk _ c

theorem same_iff (n:ℕ) (v:V) (c d:V→Fin p) : wallType N n v c=wallType N n v d ↔ Same N n c d v :=
  Quotient.eq

private noncomputable def extendOn [NeZero p] (s:Finset V) (c:s→Fin p) (v:V):Fin p :=
  if h:v∈s then c ⟨v,h⟩ else 0

instance wallType_finite [NeZero p] (n:ℕ) (v:V) : Finite (WallType N n v p) := by
  let s:=zone N n v
  apply Finite.of_surjective (fun c:s→Fin p=>wallType N n v (extendOn s c))
  intro t
  obtain ⟨c,rfl⟩:=Quotient.exists_rep t
  refine ⟨fun x=>c x.val,Quotient.sound (agreement N n _ c v ?_)⟩
  intro x hx; simp [extendOn,show x∈s from hx]

theorem wallType_clopen [NeZero p] (n:ℕ) (v:V) (t:WallType N n v p) :
    IsClopen {c | wallType N n v c=t} := by
  let s:=zone N n v
  let R (c:V→Fin p) (x:s):=c x.val
  have cont:Continuous R:=continuous_pi (fun x=>continuous_apply x.val)
  let local_ (f:s→Fin p):=wallType N n v (extendOn s f)
  have agree (c:V→Fin p):local_ (R c)=wallType N n v c:=by
    apply (same_iff ..).mpr
    exact agreement N n _ c v (by intro x hx; simp [extendOn,R,show x∈s from hx])
  have eq:{c | wallType N n v c=t}=R ⁻¹' {f | local_ f=t}:=Set.ext (fun c=>by simp [agree])
  rw [eq]; exact (isClopen_discrete _).preimage cont

theorem same_natural (f:V≃V) (move:∀x y,y∈N x ↔ f y∈N (f x))
    (n:ℕ) (v:V) (c d:V→Fin p) : Same N n (c∘f) (d∘f) v ↔ Same N n c d (f v) := by
  induction n generalizing v with
  | zero=>rfl
  | succ n ih=>
    constructor
    · intro h; refine ⟨h.1,?_⟩
      intro z hz lt_
      obtain ⟨w,rfl⟩:=f.surjective z
      exact (ih w).mp (h.2 w ((move v w).mpr hz) lt_)
    · intro h; exact ⟨h.1,fun w hw lt_=>(ih w).mpr (h.2 _ ((move v w).mp hw) lt_)⟩

end WellNestedWordProblem.CubicalGeometry.WallColoring
#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.wallType_clopen
#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.same_natural
