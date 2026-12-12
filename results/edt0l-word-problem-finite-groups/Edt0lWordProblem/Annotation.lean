import Edt0lWordProblem.Decoder

/-!
# Annotating a sentential form with the entry states of its descendants

The suffix of a table sequence maps each symbol to a list. Decoding these
lists from left to right assigns an entry state to each occurrence. The
exit states and the outputs of length at most one suffice for exchanging
suffixes. There is no need to store unbounded outputs in the record.
-/

namespace Edt0lWordProblem.Decoder

universe u

variable {X Y V G : Type u} [Group G] {e : FreeMonoid X →* G} {f : FreeMonoid Y →* G}

abbrev Symbol (X V : Type u) := X ⊕ V

variable (d : Decoder V e f)

abbrev Label := Symbol X V × d.Q
abbrev Record := d.Label → d.Q × Option (Option Y)

variable (g : Symbol X V → List (Symbol X V))

def labels (q : d.Q) : List (Symbol X V) → List d.Label
  | [] => []
  | a :: s => (a,q) :: labels (d.run q (g a)).1 s

def marked (a : d.Label) : List (Option Y) := (d.run a.2 (g a.1)).2

def out (a : d.Label) : List Y := erase (d.marked g a)

private def short : List Y → Option (Option Y)
  | [] => some none
  | [x] => some (some x)
  | _ => none

private lemma short_eq {s t : List Y} (h : short s = short t) (hs : s.length ≤ 1) :
    s = t := by
  match s, t with
  | [], [] | [], [_] | [], _::_::_ | [_], [] | [_], [_] | [_], _::_::_ | _::_::_, _ =>
    simp_all [short]

def summary : d.Record := fun a => ((d.run a.2 (g a.1)).1, short (d.out g a))

theorem summary_short {g g' : Symbol X V → List (Symbol X V)}
    (h : d.summary g = d.summary g') (a : d.Label) (ha : (d.out g a).length ≤ 1) :
    d.out g a = d.out g' a :=
  short_eq (congrArg Prod.snd (congrFun h a)) ha

@[simp] lemma labels_length (q : d.Q) (s : List (Symbol X V)) :
    (d.labels g q s).length = s.length := by
  induction s generalizing q <;> simp_all [labels]

theorem labels_marked (q : d.Q) (s : List (Symbol X V)) :
    (d.labels g q s).flatMap (d.marked g) = (d.run q (s.flatMap g)).2 := by
  induction s generalizing q with
  | nil => simp [labels, d.nil]
  | cons a s ih => simp only [labels, List.flatMap_cons, ih, d.append]; rfl

theorem labels_out (q : d.Q) (s : List (Symbol X V)) :
    (d.labels g q s).flatMap (d.out g) = erase (d.run q (s.flatMap g)).2 := by
  induction s generalizing q with
  | nil => simp [labels, d.nil]
  | cons a s ih => simp only [labels, List.flatMap_cons, ih, d.append, erase_append]; rfl

theorem summary_exchange {g g' : Symbol X V → List (Symbol X V)}
    (h : d.summary g = d.summary g') (q : d.Q) (s : List (Symbol X V)) :
    (d.run q (s.flatMap g)).1 = (d.run q (s.flatMap g')).1 ∧
      d.labels g q s = d.labels g' q s := by
  induction s generalizing q with
  | nil => exact ⟨rfl, rfl⟩
  | cons a s ih =>
    have he := congrArg Prod.fst (congrFun h (a,q))
    change (d.run q (g a)).1 = (d.run q (g' a)).1 at he
    simp only [labels, List.flatMap_cons, d.append, he]
    exact ⟨(ih _).1, congrArg (List.cons (a,q)) (ih _).2⟩

private theorem labels_append (q : d.Q) (s t : List (Symbol X V)) :
    d.labels g q (s ++ t) =
      d.labels g q s ++ d.labels g (d.run q (s.flatMap g)).1 t := by
  induction s generalizing q with
  | nil => simp [labels, d.nil]
  | cons a s ih => simp only [List.cons_append, labels, ih, List.flatMap_cons, d.append]

/-- One rewrite replaces each annotated symbol by its annotated children. -/
theorem labels_refine {g g' F : Symbol X V → List (Symbol X V)}
    (h : ∀ a, (F a).flatMap g' = g a) (q : d.Q) (s : List (Symbol X V)) :
    d.labels g' q (s.flatMap F) =
      (d.labels g q s).flatMap (fun a => d.labels g' a.2 (F a.1)) := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih => simp only [labels, List.flatMap_cons, labels_append, h, ih]

end Edt0lWordProblem.Decoder
