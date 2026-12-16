import HeadInverseHom

/-! Inverse images of head languages by a deterministic finite-state writer.
A letter can write any prescribed finite word, including the empty word. -/
namespace MullerSchupp.HeadStateWriting
open MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences MullerSchupp.HeadTransduction
variable {N Q T U : Type}

structure Writer (Q U T : Type) where
  step : Q → U → Q
  word : Q → U → List T

def Writer.finish (d : Writer Q U T) (p : Q) : List U → Q
  | [] => p
  | a::w => d.finish (d.step p a) w

def Writer.write (d : Writer Q U T) (p : Q) : List U → List T
  | [] => []
  | a::w => d.word p a ++ d.write (d.step p a) w

variable (d : Writer Q U T) (qs : List Q) (us : List U)

def pendingValues := [] :: qs.flatMap fun q => us.flatMap fun u => MullerSchupp.HeadInverseHom.suffixes (d.word q u)
abbrev State := Q × {s : List T // s ∈ pendingValues d qs us}
def idle (q : Q) : State d qs us := (q,⟨[],by simp [pendingValues]⟩)

inductive Edge : Edges (State d qs us) T U where
  | emit {p q u} : p.2.val=[] → q.2.val=d.word p.1 u → q.1=d.step p.1 u →
      Edge p none (some u) q
  | read {p q a} : p.2.val=a::q.2.val → p.1=q.1 → Edge p (some a) none q

private theorem invariant {p q v w} (path : Path (Edge d qs us) p v w q) :
    d.finish p.1 w=q.1 ∧ p.2.val ++ d.write p.1 w = v ++ q.2.val := by
  induction path with
  | nil => simp [Writer.finish,Writer.write]
  | cons edge _ ih =>
    cases edge with
    | emit empty filled step =>
      simpa [empty,Writer.finish,Writer.write,← step,← filled] using ih
    | read head same => simp [head,same,ih]

private theorem drain (p : State d qs us) :
    Path (Edge d qs us) p p.2.val [] (idle d qs us p.1) := by
  obtain ⟨q,s,hs⟩ := p
  induction s with
  | nil => exact .nil _
  | cons a s ih =>
    have tail : s ∈ pendingValues d qs us := by
      rcases List.mem_cons.mp hs with bad | mem
      · cases bad
      · obtain ⟨q,hq,member⟩ := List.mem_flatMap.mp mem
        obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp member
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q,hq,
          List.mem_flatMap.mpr ⟨u,hu,MullerSchupp.HeadInverseHom.tail_suffix _ m⟩⟩)
    exact Path.cons (Edge.read (p := (q,⟨a::s,hs⟩)) (q := (q,⟨s,tail⟩)) rfl rfl) (ih tail)

private theorem encode (hq : ∀ q, q ∈ qs) (hu : ∀ u, u ∈ us) (p : Q) (w : List U) :
    Path (Edge d qs us) (idle d qs us p) (d.write p w) w (idle d qs us (d.finish p w)) := by
  induction w generalizing p with
  | nil => exact .nil _
  | cons a w ih =>
    let next : State d qs us := (d.step p a,⟨d.word p a,List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨p,hq _,List.mem_flatMap.mpr ⟨a,hu _,MullerSchupp.HeadInverseHom.self_suffix _⟩⟩)⟩)
    have one : Path (Edge d qs us) (idle d qs us p) (d.word p a) [a] (idle d qs us (d.step p a)) :=
      Path.cons (Edge.emit (p := idle d qs us p) (q := next) rfl rfl rfl) (drain d qs us next)
    exact one.join (ih (d.step p a))

theorem path_exact (hq : ∀ q, q ∈ qs) (hu : ∀ u, u ∈ us) (p q : Q) (w : List U) (v : List T) :
    Path (Edge d qs us) (idle d qs us p) v w (idle d qs us q) ↔
      d.finish p w=q ∧ d.write p w=v := by
  constructor
  · intro path; simpa [idle] using invariant d qs us path
  · rintro ⟨rfl,rfl⟩; exact encode d qs us hq hu p w

def inverse (h : HeadRules N T) (s : N) (p q : Q) :=
  grammar h (Edge d qs us) s (idle d qs us p) (idle d qs us q)

theorem root_exact (h : HeadRules N T) (s : N) (hq : ∀ q, q ∈ qs) (hu : ∀ u, u ∈ us)
    (p q : Q) (w : List U) : Accepted (inverse d qs us h s p q) .root w ↔
      d.finish p w=q ∧ Accepted h s (d.write p w) := by
  rw [inverse,MullerSchupp.HeadTransduction.root_exact]
  constructor
  · rintro ⟨v,yes,path⟩
    obtain ⟨goal,same⟩ := (path_exact d qs us hq hu p q w v).mp path
    exact ⟨goal,same.symm ▸ yes⟩
  · rintro ⟨rfl,yes⟩
    exact ⟨_,yes,encode d qs us hq hu p w⟩

def states : List (State d qs us) := qs.flatMap fun q => (pendingValues d qs us).attach.map (q,·)
theorem states_cover (hq : ∀ q, q ∈ qs) (x : State d qs us) : x ∈ states d qs us :=
  List.mem_flatMap.mpr ⟨x.1,hq _,List.mem_map.mpr ⟨x.2,List.mem_attach _ _,rfl⟩⟩

noncomputable def book (h : HeadRules N T) (s : N) (ns : List N) (ts : List T)
    (hn : ∀ a, a ∈ ns) (ht : ∀ t, t ∈ ts) (hq : ∀ q, q ∈ qs) (hu : ∀ u, u ∈ us) (p q : Q) :
    FiniteRules (inverse d qs us h s p q) :=
  MullerSchupp.HeadRegular.bookOfFinite _ (MullerSchupp.HeadInverseHom.names ns (states d qs us) ts us)
    (MullerSchupp.HeadInverseHom.names_cover ns _ ts us hn (states_cover d qs us hq) ht hu) us hu

end MullerSchupp.HeadStateWriting
