import WellNestedWordProblem.CubicalGeometry.FillingInjectivity

/-! Electric geodesics spelled by actual ordinary and tagged peripheral
letters. Every subword is again a geodesic, and its tags are exactly
those prescribed by that word. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

def Straight (m : Marking ev) (w : List (Letter P)) :=
  (∀a∈w,Small m a) ∧ cutLength m P (read w)=w.length

theorem letter_step (x : G) (a : Letter P) (h : Small m a) :
    TagStep m P x (x*a.value) (Tape.siteTag (x,a)) := by
  cases a with
  | ordinary g => exact (MullerSchupp.CenterGeometry.dist_offset m.norm x g).le.trans h
  | peripheral i t => exact ⟨rfl,congrArg (Coset.mk i) (QuotientGroup.mk_mul_of_mem x t.property)⟩

theorem tag_short {x y : G} {u : Option (Coset P)} (h : TagStep m P x y u) :
    (electricDistance m P).d x y≤1 := by
  apply raw_short
  cases u with
  | none => exact Or.inl h
  | some v => exact Or.inr ⟨v,h⟩

theorem word_length_bound (x : G) (w : List (Letter P)) (small : ∀a∈w,Small m a) :
    (electricDistance m P).d x (x*read w)≤w.length := by
  induction w generalizing x with
  | nil => simp [(electricDistance m P).refl]
  | cons a s ih =>
    have one := tag_short (letter_step x a (small _ List.mem_cons_self))
    have tail := ih (x*a.value) (fun b hb => small b (List.mem_cons_of_mem _ hb))
    have tri := (electricDistance m P).triangle x (x*a.value) (x*a.value*read s)
    simp only [List.length_cons,read_cons,←mul_assoc]; omega

private theorem distance_read (x : G) (w : List (Letter P)) :
    (electricDistance m P).d x (x*read w)=cutLength m P (read w) := by
  simpa only [mul_one,cutLength] using electric_translate m P x 1 (read w)

theorem Straight.split {a b : List (Letter P)} (h : Straight m (a++b)) : Straight m a ∧ Straight m b := by
  have ha : ∀c∈a,Small m c := fun c hc => h.1 c (List.mem_append_left _ hc)
  have hb : ∀c∈b,Small m c := fun c hc => h.1 c (List.mem_append_right _ hc)
  have low := word_length_bound (1:G) a ha
  have high := word_length_bound (read a) b hb
  have tri := (electricDistance m P).triangle 1 (read a) (read a*read b)
  have full := h.2
  rw [distance_read] at low high
  change (electricDistance m P).d 1 (read (a++b))=_ at full
  rw [read_append,List.length_append] at full
  change (electricDistance m P).d 1 (read a)≤_ at low
  rw [distance_read] at tri
  change cutLength m P (read a)≤_ at low
  change _≤cutLength m P (read a)+cutLength m P (read b) at tri
  exact ⟨⟨ha,by omega⟩,⟨hb,by omega⟩⟩

def position (x : G) (w : List (Letter P)) (i : Nat) := x*read (w.take i)

theorem position_step (x : G) (w : List (Letter P)) (i : Nat) (hi : i<w.length) :
    position x w (i+1)=position x w i*w[i].value := by
  unfold position
  rw [List.take_succ_eq_append_getElem hi,read_append,read_cons,read_nil,mul_one,mul_assoc]

theorem position_dist (x : G) (w : List (Letter P)) (h : Straight m w) (i j) (ij : i≤j) (hi : j≤w.length) :
    (electricDistance m P).d (position x w i) (position x w j)=j-i := by
  let v := (w.drop i).take (j-i)
  have rest := (show Straight m (w.take i++w.drop i) by simpa using h).split.2
  have sub : Straight m v := (show Straight m (v++(w.drop i).drop (j-i)) by simpa [v] using rest).split.1
  have append : w.take i++v=w.take j := by
    simpa [v,Nat.add_sub_of_le ij] using (List.take_add (l:=w) (i:=i) (j:=j-i)).symm
  have path : position x w j=position x w i*read v := by unfold position; rw [←append,read_append,mul_assoc]
  rw [path,distance_read,sub.2]
  simp [v]; omega

noncomputable def spelled (x : G) (w : List (Letter P)) (h : Straight m w) : TaggedArc m P where
  path := ⟨w.length,position x w,position_dist x w h⟩
  tag := fun i => if hi : i<w.length then Tape.siteTag (position x w i,w[i]) else none
  step := by
    intro i hi
    change i<w.length at hi
    simp only [dite_eq_left hi,position_step x w i hi]
    exact letter_step _ _ (h.1 _ (List.getElem_mem hi))

@[simp] theorem spelled_first (x : G) (w : List (Letter P)) (h : Straight m w) :
    (spelled x w h).path.first=x := by simp [spelled,Arc.first,position]

@[simp] theorem spelled_last (x : G) (w : List (Letter P)) (h : Straight m w) :
    (spelled x w h).path.last=x*read w := by simp [spelled,Arc.last,position]

theorem text_site (x : G) (w : List (Letter P)) (i) (hi : i<w.length) :
    (position x w i,w[i])∈(Tape.text w).sites x := by
  induction w generalizing x i with
  | nil => contradiction
  | cons a w ih =>
    cases i with
    | zero => simp [position,Tape.text,Tape.sites]
    | succ i => exact List.mem_cons_of_mem _ (by simpa [position,Tape.text,mul_assoc] using ih (x*a.value) i (Nat.lt_of_succ_lt_succ hi))

theorem spelled_avoids (x : G) (w : List (Letter P)) (h : Straight m w) (u : Coset P)
    (miss : u∉((Tape.text w).sites x).filterMap Tape.siteTag) : (spelled x w h).avoids u := by
  intro i hi eq
  change i<w.length at hi
  exact miss (List.mem_filterMap.mpr ⟨_,text_site x w i hi,by simpa [spelled,hi] using eq⟩)

#print axioms spelled_avoids
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
