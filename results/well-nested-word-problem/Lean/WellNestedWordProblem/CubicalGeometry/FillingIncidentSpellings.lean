import WellNestedWordProblem.CubicalGeometry.PeripheralIncidence
import WellNestedWordProblem.CubicalGeometry.FillingShortcutAlphabet

/-! Cell elements have electric geodesic spellings all of whose
remaining peripheral letters can be changed by the incident filling.
Relabelling a short peripheral letter keeps both its value and its
single position in the electric geodesic. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I J : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G} {H : J→Subgroup G}

noncomputable def relabel (m : Marking ev) (B : Nat) : Letter P→Letter P
  | .ordinary g => .ordinary g
  | .peripheral i h => if m.norm.len h.val≤B then .ordinary h.val else .peripheral i h

theorem relabel_value (B : Nat) (a : Letter P) : (relabel m B a).value=a.value := by
  cases a with | ordinary => rfl | peripheral i h => simp only [relabel]; split <;> rfl

theorem relabel_read (B : Nat) (w : List (Letter P)) : read (w.map (relabel m B))=read w := by
  induction w with | nil => rfl | cons a w ih => simp [read_cons,relabel_value,ih]

theorem relabel_straight (B : Nat) (w : List (Letter P)) (straight : Straight m w) :
    Straight (shortcutMarking m P B) (w.map (relabel m B)) := by
  refine ⟨?_,?_⟩
  · intro a mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    cases b with
    | ordinary x => exact (shortcut_shorter m P B _).trans (straight.1 _ hb)
    | peripheral i h =>
      by_cases short : m.norm.len h.val≤B
      · simp only [relabel,short,↓reduceIte]
        let t : shortcutLetters m P B := ⟨h.val,Or.inr ⟨⟨i,h.property⟩,short⟩⟩
        exact unit_small (shortcutMarking m P B) t
      · simp only [relabel,short,↓reduceIte]; trivial
  · simpa only [cutLength,relabel_read,List.length_map,shortcut_electric] using straight.2

def IncidentWord (P : I→Subgroup G) (H : Subgroup G) (w : List (Letter P)) : Prop :=
  ∀l r i (h : P i),w=l++.peripheral i h::r → Infinite (P i⊓H.map (MulAut.conj (read l)⁻¹).toMonoidHom : Subgroup G)

theorem incident_spellings [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃B : Nat,∀j (g : H j),∃v : List (Letter P),read v=g.val ∧ Straight (shortcutMarking m P B) v ∧ IncidentWord P (H j) v := by
  obtain ⟨B,hit⟩ := peripheral_edge_incident C Q S hyp qc qh am
  refine ⟨B,?_⟩
  intro j g
  obtain ⟨w,eq,straight⟩ := electric_word m P g.val
  refine ⟨_,(relabel_read B w).trans eq,relabel_straight B w straight,?_⟩
  intro l r i h split_
  obtain ⟨a,t,rfl,la,rest⟩ := List.map_eq_append_iff.mp split_
  obtain ⟨c,b,rfl,label,_⟩ := List.map_eq_cons_iff.mp rest
  have src : read a=read l := (relabel_read B a).symm.trans (congrArg read la)
  have long : B<m.norm.len h.val ∧ c=.peripheral i h := by
    cases c with
    | ordinary => contradiction
    | peripheral k z =>
      by_cases small : m.norm.len z.val≤B
      · simp [relabel,small] at label
      · simp only [relabel,small,↓reduceIte] at label
        cases label
        exact ⟨by omega,rfl⟩
  obtain ⟨large,rfl⟩ := long
  let s := a++.peripheral i h::b
  let z := spelled 1 s straight
  have k : a.length<s.length := by simp [s]
  have pos : z.path.v a.length=read a := by simp [z,spelled,position,s]
  have label' : s[a.length]=.peripheral i h := by simp [s]
  have next : z.path.v (a.length+1)=read a*h.val := by
    change position 1 s (a.length+1)=_
    rw [position_step 1 s _ k,label']
    exact congrArg (· * h.val) pos
  have tag : z.tag a.length=some (representative P i (read a)) := by
    change (if hk : a.length<s.length then Tape.siteTag (position 1 s a.length,s[a.length]) else none)=_
    simp only [k,↓reduceDIte,label']
    exact congrArg (fun x => some (representative P i x)) pos
  have inc := hit j z (by simp [z]) (by simp [z,s,eq]) _ a.length k tag (by
    rw [pos,next]
    change B<m.norm.len ((read a)⁻¹*(read a*h.val))
    simpa using large)
  rw [←src]
  exact pull_incidence P i (read a) (H j) inc

#print axioms incident_spellings
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
