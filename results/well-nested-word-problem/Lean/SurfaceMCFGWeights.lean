import SurfaceMCFGExchange
import ThreeTreeParse

/-! Area potentials on the visible-component types of an arbitrary linear MCFG. -/

namespace WellNestedWordProblem.SurfaceMCFG
open WellNestedWordProblem.ThreeTree.Grammar
open WellNestedWordProblem.WellNestedInsertion (Slot Rule Raw RawLanguage Tuple single)

abbrev Rules (N : Type) (g : Nat) := List (Rule N (Letter g))

noncomputable def sample (rs : Rules N g) (s : Slot N (Letter g)) : Tuple (Letter g) := open Classical in
  if h : ∃xs,Raw rs s xs then h.choose else fun _ => []

theorem sample_ok {rs : Rules N g} {s : Slot N (Letter g)} {xs : Tuple (Letter g)} (h : Raw rs s xs) :
    Raw rs s (sample rs s) := by
  have existsValue := Exists.intro _ h
  simp [sample,existsValue,Classical.choose_spec]

def Usable (rs : Rules N g) (root : N) (s : Slot N (Letter g)) (js : List Nat)
    (c : Context (Letter g)) := Admits rs root c s ∧ holes c=js

noncomputable def outside (rs : Rules N g) (root : N) (s : Slot N (Letter g)) (js : List Nat) :
    Context (Letter g) := open Classical in
  if h : ∃c,Usable rs root s js c then h.choose else []

theorem outside_ok {rs : Rules N g} {root : N} {s : Slot N (Letter g)} {js : List Nat}
    {c : Context (Letter g)} (h : Usable rs root s js c) :
    Usable rs root s js (outside rs root s js) := by
  have existsValue := Exists.intro _ h
  simp [outside,existsValue,Classical.choose_spec]

noncomputable def potential (rs : Rules N g) (root : N) (s : Slot N (Letter g)) (js : List Nat)
    (xs : Tuple (Letter g)) : Int :=
  let c := outside rs root s js
  area (plug c xs)-area (plug c (sample rs s))

theorem potential_eq {rs : Rules N g} {root : N} {s : Slot N (Letter g)} {js : List Nat}
    (sound : ∀w,RawLanguage rs root w→Null w) {c : Context (Letter g)} (use : Usable rs root s js c)
    (room : 2^(2*js.length)≤g) {xs : Tuple (Letter g)} (h : Raw rs s xs) :
    area (plug c xs)-area (plug c (sample rs s))=potential rs root s js xs := by
  have other := outside_ok use
  have old := sample_ok h
  exact four_word c _ _ _ (use.2.trans other.2.symm) (use.2 ▸ room)
    (sound _ (use.1 _ h)) (sound _ (use.1 _ old))
    (sound _ (other.1 _ h)) (sound _ (other.1 _ old))

def childPattern (π : Rule N (Letter g)) (js : List Nat) (i : Fin π.n) : List Nat :=
  js.flatMap (fun j => coord π j i)

noncomputable def constant (rs : Rules N g) (root : N) (π : Rule N (Letter g)) (js : List Nat) : Int :=
  potential rs root (.name π.head) js (π.eval (fun i => sample rs (π.child i)))

def total (l : List α) (f : α→Int) := (l.map f).sum

private noncomputable def switch (actual base : A→B) (l : List A) : A→B := open Classical in
  fun i => if i∈l then actual i else base i

private theorem switch_cons (actual base : Fin n→Tuple T) (i : Fin n) (l : List (Fin n)) :
    switch actual base (i::l)=replace (switch actual base l) i (actual i) := by
  funext j
  by_cases eq : j=i <;> simp [switch,replace,eq]

/-- Replacing children one at a time leaves the same signed contribution in
every enclosing successful context, including when a child is invisible. -/
theorem rule_additive {rs : Rules N g} {root : N} (π : Rule N (Letter g)) (hm : π∈rs)
    (sound : ∀w,RawLanguage rs root w→Null w) (args : Fin π.n→Tuple (Letter g))
    (kids : ∀i,Raw rs (π.child i) (args i)) (c : Context (Letter g))
    (adm : Admits rs root c (.name π.head))
    (r0 : 2^(2*(holes c).length)≤g)
    (ri : ∀i,2^(2*(childPattern π (holes c) i).length)≤g) :
    potential rs root (.name π.head) (holes c) (π.eval args)=
       constant rs root π (holes c) +
       total (List.finRange π.n) (fun i => potential rs root (π.child i) (childPattern π (holes c) i) (args i)) := by
  let base := fun i => sample rs (π.child i)
  let D := fun l => switch args base l
  let contrib := fun i => potential rs root (π.child i) (childPattern π (holes c) i) (args i)
  have each (l : List (Fin π.n)) (i : Fin π.n) : Raw rs (π.child i) (D l i) := by
    by_cases h : i∈l
    · simpa [D,switch,h] using kids i
    · simpa [D,switch,h,base] using sample_ok (kids i)
  have replaceAll (l : List (Fin π.n)) (nd : l.Nodup) :
      area (plug c (π.eval (D l)))-area (plug c (π.eval base))=total l contrib := by
    induction l with
    | nil =>
      have e : D []=base := by funext i; simp [D,switch]
      simp [e,total]
    | cons i l ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      let d := focus π (D l) i c
      have use : Usable rs root (π.child i) (childPattern π (holes c) i) d :=
        ⟨focus_admits π hm _ (each l) i adm,holes_focus ..⟩
      have swap := potential_eq sound use (ri i) (kids i)
      have switched : D (i::l)=replace (D l) i (args i) := switch_cons .. 
      have keeps : replace (D l) i (sample rs (π.child i))=D l := by
        funext j
        by_cases q : j=i
        · subst j; simp [replace,D,switch,fresh,base]
        · simp [replace,q]
      simp only [d,plug_focus,keeps,←switched] at swap
      have before := ih rest
      change _=contrib i+total l contrib
      change _=contrib i at swap
      omega
  have all := replaceAll _ (List.nodup_finRange π.n)
  have ends : D (List.finRange π.n)=args := by funext i; simp [D,switch]
  rw [ends] at all
  have original := potential_eq sound (c := c) (js := holes c) ⟨adm,rfl⟩ r0 (Raw.prod π hm args kids)
  have reference := potential_eq sound (c := c) (js := holes c) ⟨adm,rfl⟩ r0
    (Raw.prod π hm base (fun i => sample_ok (kids i)))
  change potential rs root (.name π.head) (holes c) (π.eval args)=
    potential rs root (.name π.head) (holes c) (π.eval base)+total _ contrib
  omega

end WellNestedWordProblem.SurfaceMCFG
