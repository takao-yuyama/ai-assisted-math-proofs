import WellNestedWordProblem.CubicalGeometry.FillingHoleReturns

/-! Canonical peripheral boundaries. Each interval between two successive
cut attachments is a single letter, including identity letters for empty
intervals. This gives an exact bound on the number of polygon sides. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

def Pure (i : I) (w : List (Letter P)) := ∃ t : List (P i), w=t.map (Letter.peripheral i)

theorem Pure.cons {i : I} {w : List (Letter P)} {a : Letter P} (pure : Pure i (a::w)) :
    a.value∈P i ∧ Pure i w := by
  obtain ⟨t,e⟩ := pure
  cases t with
  | nil => simp at e
  | cons h t =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨h.property,t,rfl⟩

theorem pure_read (i : I) (w : List (P i)) : read (w.map (Letter.peripheral i))=(w.prod:G) := by
  induction w with
  | nil => simp [read]
  | cons h w ih => simp [Letter.value,ih]

theorem Boundary.of_same_read {i : I} {u v : List (Letter P)} (before : Boundary N i u)
    (after : Pure i v) (same : read v=read u) : Boundary N i v := by
  obtain ⟨s,rfl,mem⟩ := before
  obtain ⟨t,rfl⟩ := after
  simp only [pure_read] at same
  exact ⟨t,rfl,(Subtype.ext same : t.prod=s.prod) ▸ mem⟩

namespace Tape
inductive FrameForm (i : I) : Tape P → Prop
  | last (a : P i) : FrameForm i (.write (.peripheral i a) .nil)
  | next (a : P i) (t : G) (j : I) (b : Tape P) {r : Tape P} (tail : FrameForm i r) :
      FrameForm i (.write (.peripheral i a) (.graft t j b r))

theorem FrameForm.pure {i : I} {s : Tape P} (shape : FrameForm i s) : Pure i s.outer := by
  induction shape with
  | last a => exact ⟨[a],rfl⟩
  | next a t j b h ih =>
    obtain ⟨v,eq⟩ := ih
    exact ⟨a::v,congrArg (Letter.peripheral i a::·) eq⟩

def arranged : Tape P → Prop
  | .nil => True
  | .write _ r => r.arranged
  | .graft _ i b r => b.FrameForm i ∧ b.arranged ∧ r.arranged

noncomputable def restrict (i : I) (a : G) : P i := by
  classical
  exact if h : a∈P i then ⟨a,h⟩ else 1

noncomputable def compact (i : I) (a : P i) : Tape P → Tape P
  | .nil => .write (.peripheral i a) .nil
  | .write c r => compact i (a*restrict i c.value) r
  | .graft t j b r => .write (.peripheral i a) (.graft t j b (compact i 1 r))

theorem compact_shape (i : I) (s : Tape P) (a : P i) : (s.compact i a).FrameForm i := by
  induction s generalizing a with
  | nil => exact .last _
  | write c r ih => exact ih _
  | graft t j b r _ ih => exact .next _ _ _ _ (ih _)

theorem compact_data (i : I) (s : Tape P) (a : P i) (pure : Pure i s.outer) :
    (s.compact i a).walk=(a:G)*s.walk ∧ read (s.compact i a).outer=(a:G)*read s.outer ∧
    (s.Good N → (s.compact i a).Good N) ∧ (s.arranged → (s.compact i a).arranged) ∧
    (s.compact i a).holes=s.holes ∧ ∀ d, (s.compact i a).cost d=s.cost d := by
  classical
  induction s generalizing a with
  | nil => simp [compact,walk,outer,Letter.value,Good,arranged,holes,cost]
  | write c r ih =>
    obtain ⟨inside,tail⟩ := pure.cons
    obtain ⟨wv,rv,ok,shape,n,dist⟩ := ih (a*restrict i c.value) tail
    refine ⟨?_,?_,ok,shape,n,dist⟩
    · simpa [compact,walk,restrict,inside,mul_assoc] using wv
    · simpa [compact,outer,restrict,inside,mul_assoc] using rv
  | graft t j b r _ ih =>
    obtain ⟨wv,rv,ok,shape,n,dist⟩ := ih 1 pure
    refine ⟨?_,?_,fun h => ⟨h.1,h.2.1,ok h.2.2⟩,fun h => ⟨h.1,h.2.1,shape h.2.2⟩,?_,?_⟩
    · simp [compact,walk,Letter.value,wv]
    · simp [compact,outer,Letter.value,rv]
    · simp [compact,holes,n]
    · intro d; simp [compact,cost,dist]

noncomputable def normalize : Tape P → Tape P
  | .nil => .nil
  | .write c r => .write c r.normalize
  | .graft t i b r => .graft t i (b.normalize.compact i 1) r.normalize

theorem normalize_data (s : Tape P) (legal : s.Good N) :
    s.normalize.outer=s.outer ∧ s.normalize.walk=s.walk ∧ s.normalize.Good N ∧ s.normalize.arranged ∧
    s.normalize.holes=s.holes ∧ ∀ d,s.normalize.cost d=s.cost d := by
  induction s with
  | nil => exact ⟨rfl,rfl,trivial,trivial,rfl,fun _ => rfl⟩
  | write c r ih =>
    obtain ⟨out,wt,ok,shape,n,dist⟩ := ih legal
    exact ⟨congrArg (c::·) out,congrArg (c.value*·) wt,ok,shape,n,dist⟩
  | graft t i b r ib ir =>
    obtain ⟨inner,bound,rest⟩ := legal
    obtain ⟨bo,bw,bg,ba,bn,bc⟩ := ib inner
    obtain ⟨ro,rw_,rg,ra,rn,rc⟩ := ir rest
    have boundary : Boundary N i b.normalize.outer := bo ▸ bound
    obtain ⟨arcs,eq,_⟩ := boundary
    obtain ⟨v,w,ok,form,n,dist⟩ := compact_data (N:=N) i b.normalize 1 ⟨arcs,eq⟩
    have arranged := compact_shape i b.normalize 1
    have new_ := (bo ▸ bound : Boundary N i b.normalize.outer).of_same_read arranged.pure (by simpa using w)
    refine ⟨ro,?_,⟨ok bg,new_,rg⟩,⟨arranged,form ba,ra⟩,?_,?_⟩
    · simp [normalize,walk,v,bw,rw_]
    · simp [normalize,holes,n,bn,rn]
    · intro d; simp [normalize,cost,dist,bc,rc]

end Tape

theorem LeastDiagram.arrange {d : G → Nat} {w : List (Letter P)} {s : Tape P} (best : LeastDiagram N d w s) :
    LeastDiagram N d w s.normalize ∧ s.normalize.arranged := by
  obtain ⟨out,walk,ok,shape,num,cost⟩ := s.normalize_data best.typed
  exact ⟨⟨⟨out.trans best.outside,walk.trans best.closed,ok⟩,fun z hz => num ▸ best.leastHoles z hz,
    fun z hz eq => (cost d) ▸ best.leastCuts z hz (eq.trans num)⟩,shape⟩

#print axioms LeastDiagram.arrange
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
