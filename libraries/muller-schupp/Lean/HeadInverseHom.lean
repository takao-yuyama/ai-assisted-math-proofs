import HeadTransduction
import HeadRegular

/-! Arbitrary inverse word homomorphisms, including erasing letters. The finite
transducer emits a new letter in the empty state, stores its prescribed image,
then consumes that stored word before it may emit another letter. -/
namespace MullerSchupp.HeadInverseHom
open MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences MullerSchupp.HeadTransduction
variable {N T U : Type}

def suffixes (w : List T) : List (List T) :=
  match w with
  | [] => [[]]
  | a::xs => (a::xs)::suffixes xs

theorem self_suffix (w : List T) : w ∈ suffixes w := by cases w <;> simp [suffixes]
theorem tail_suffix {t : T} {s : List T} (w : List T)
    (mem : t::s ∈ suffixes w) : s ∈ suffixes w := by
  induction w with
  | nil => simp [suffixes] at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with eq | later
    · exact List.mem_cons_of_mem _ ((List.cons.inj eq).2 ▸ self_suffix xs)
    · exact List.mem_cons_of_mem _ (ih later)

def values (us : List U) (f : U → List T) := [] :: us.flatMap (fun u => suffixes (f u))
abbrev State (us : List U) (f : U → List T) := {s : List T // s ∈ values us f}
def idle (us : List U) (f : U → List T) : State us f := ⟨[],by simp [values]⟩

inductive Edge {us : List U} (f : U → List T) : Edges (State us f) T U where
  | emit {p q u} : p.val=[] → q.val=f u → Edge f p none (some u) q
  | read {p q t} : p.val=t::q.val → Edge f p (some t) none q

private theorem pending {us : List U} {f : U → List T} {p q a b}
    (path : Path (Edge f) (p : State us f) a b q) :
    p.val ++ b.flatMap f = a ++ q.val := by
  induction path with
  | nil => simp
  | cons edge _ ih =>
    cases edge with
    | emit empty image => simpa [empty,← image] using ih
    | read e => simp [e,ih]

private theorem drain {us : List U} {f : U → List T} (p : State us f) :
    Path (Edge f) p p.val [] (idle us f) := by
  obtain ⟨s,hs⟩ := p
  induction s with
  | nil => exact .nil _
  | cons t s ih =>
    have tail : s ∈ values us f := by
      rcases List.mem_cons.mp hs with bad | h
      · cases bad
      · obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp h
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu,tail_suffix _ mem⟩)
    exact Path.cons (Edge.read (q := ⟨s,tail⟩) rfl) (ih tail)

private theorem encode {us : List U} (hu : ∀ u, u ∈ us) (f : U → List T) (w : List U) :
    Path (Edge f) (idle us f) (w.flatMap f) w (idle us f) := by
  induction w with
  | nil => exact .nil _
  | cons u w ih =>
    let ready : State us f := ⟨f u,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu u,self_suffix _⟩)⟩
    have one : Path (Edge f) (idle us f) (f u) [u] (idle us f) :=
      Path.cons (Edge.emit (p := idle us f) (q := ready) rfl rfl) (drain ready)
    exact one.join ih

theorem path_exact {us : List U} (hu : ∀ u, u ∈ us) (f : U → List T) (w : List U) (v : List T) :
    Path (Edge f) (idle us f) v w (idle us f) ↔ w.flatMap f=v := by
  constructor
  · intro p; simpa [idle] using pending p
  · rintro rfl; exact encode hu f w

def inverse (h : HeadRules N T) (s : N) (us : List U) (f : U → List T) :=
  grammar h (Edge f) s (idle us f) (idle us f)

theorem root_exact (h : HeadRules N T) (s : N) (us : List U) (hu : ∀ u, u ∈ us)
    (f : U → List T) (w : List U) :
    Accepted (inverse h s us f) .root w ↔ Accepted h s (w.flatMap f) := by
  rw [inverse,MullerSchupp.HeadTransduction.root_exact]
  constructor
  · rintro ⟨v,yes,path⟩
    exact ((path_exact hu f w v).mp path).symm ▸ yes
  · intro yes
    exact ⟨_,yes,encode hu f w⟩

def opts (xs : List T) := none :: xs.map some
theorem opts_mem (xs : List T) (all : ∀ t, t ∈ xs) (a : Option T) : a ∈ opts xs := by
  cases a <;> simp [opts,all]

def names {Q : Type} (ns : List N) (qs : List Q) (ts : List T) (us : List U) :
    List (Name N Q T U) :=
  .root :: (ns.flatMap fun a => qs.flatMap fun p => qs.flatMap fun q =>
    qs.flatMap fun r => qs.map fun s => .tag a p q r s) ++
    (opts us).map Name.emitL ++ (opts us).map Name.emitR ++
    (qs.flatMap fun p => (opts ts).flatMap fun a => qs.map fun q => .scanL p a q) ++
    (qs.flatMap fun p => (opts ts).flatMap fun a => qs.map fun q => .scanR p a q)

theorem names_cover {Q : Type} (ns : List N) (qs : List Q) (ts : List T) (us : List U)
    (hn : ∀ a, a ∈ ns) (hq : ∀ q, q ∈ qs) (ht : ∀ t, t ∈ ts) (hu : ∀ u, u ∈ us)
    (v : Name N Q T U) : v ∈ names ns qs ts us := by
  cases v <;> simp [names,hn,hq,opts_mem ts ht,opts_mem us hu]

noncomputable def book (h : HeadRules N T) (s : N) (ns : List N) (hn : ∀ a, a ∈ ns)
    (ts : List T) (ht : ∀ t, t ∈ ts) (us : List U) (hu : ∀ u, u ∈ us) (f : U → List T) :
    FiniteRules (inverse h s us f) :=
  MullerSchupp.HeadRegular.bookOfFinite _ (names ns (values us f).attach ts us)
    (names_cover ns _ ts us hn (List.mem_attach _) ht hu) us hu

end MullerSchupp.HeadInverseHom
