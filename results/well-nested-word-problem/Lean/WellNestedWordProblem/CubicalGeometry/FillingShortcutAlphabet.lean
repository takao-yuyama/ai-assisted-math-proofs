import WellNestedWordProblem.CubicalGeometry.FillingImageMetric

/-! Adding bounded peripheral elements as ordinary generators does
not change the electric metric. It lets a short peripheral letter
carry an ordinary label in exactly the same geodesic spelling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G}

def shortcutLetters (m : Marking ev) (P : I→Subgroup G) (B : Nat) : Set G :=
  {g | m.norm.len g≤1 ∨ ((∃i,g∈P i) ∧ m.norm.len g≤B)}

theorem shortcut_bound (m : Marking ev) (P : I→Subgroup G) (B : Nat)
    (g : shortcutLetters m P B) : m.norm.len g.val≤max 1 B := by
  rcases g.property with old|⟨_,short⟩
  · exact old.trans (Nat.le_max_left ..)
  · exact short.trans (Nat.le_max_right ..)

def oldLetter (m : Marking ev) (P : I→Subgroup G) (B : Nat) (a : T) : shortcutLetters m P B :=
  ⟨ev a,Or.inl (unit_small m a)⟩

theorem read_old (m : Marking ev) (P : I→Subgroup G) (B : Nat) (w : List T) :
    MullerSchupp.GrammarDifferences.read Subtype.val (w.map (oldLetter m P B))=MullerSchupp.GrammarDifferences.read ev w := by
  induction w with | nil => rfl | cons a w ih => exact congrArg (ev a*·) ih

noncomputable def shortcutMarking (m : Marking ev) (P : I→Subgroup G) (B : Nat) :
    Marking (Subtype.val : shortcutLetters m P B→G) := by
  classical
  have finite : (shortcutLetters m P B).Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m 1 (max 1 B)).finite_toSet.subset
    intro g hg
    apply MullerSchupp.Treewidth.contains_ball
    have cap := shortcut_bound m P B ⟨g,hg⟩
    change m.norm.len (1⁻¹*g)≤_
    simpa using cap
  let _ := finite.fintype
  refine ⟨Finset.univ.toList,by simp,?_,?_⟩
  · intro a
    refine ⟨⟨a.val⁻¹,?_⟩,rfl⟩
    rcases a.property with small|⟨⟨i,mem⟩,short⟩
    · exact Or.inl ((m.norm.inverse _).le.trans small)
    · exact Or.inr ⟨⟨i,(P i).inv_mem mem⟩,(m.norm.inverse _).le.trans short⟩
  · intro g
    obtain ⟨w,eq⟩ := m.generates g
    exact ⟨w.map (oldLetter m P B),(read_old m P B w).trans eq⟩

variable (m : Marking ev) (P : I→Subgroup G) (B : Nat)

theorem shortcut_shorter (g : G) : (shortcutMarking m P B).norm.len g≤m.norm.len g := by
  obtain ⟨w,eq,len⟩ := m.shortest g
  have small := (shortcutMarking m P B).read_le (w.map (oldLetter m P B))
  rw [read_old,eq,List.length_map,len] at small
  exact small

theorem shortcut_longer (g : G) : m.norm.len g≤max 1 B*(shortcutMarking m P B).norm.len g := by
  obtain ⟨w,eq,len⟩ := (shortcutMarking m P B).shortest g
  rw [←len,←eq]
  clear eq len
  induction w with
  | nil => simpa using m.norm.unit.le
  | cons a w ih =>
    change m.norm.len (a.val*MullerSchupp.GrammarDifferences.read Subtype.val w)≤max 1 B*(w.length+1)
    rw [Nat.mul_succ,Nat.add_comm]
    exact (m.norm.mult ..).trans (Nat.add_le_add (shortcut_bound m P B a) ih)

theorem shortcut_unit (g : G) (small : (shortcutMarking m P B).norm.len g≤1) : g∈shortcutLetters m P B := by
  obtain ⟨w,eq,len⟩ := (shortcutMarking m P B).shortest g
  have le := len.le.trans small
  cases w with
  | nil => obtain rfl : g=1 := eq.symm; exact Or.inl (m.norm.unit.le.trans (by omega))
  | cons a w =>
    change w.length+1≤1 at le
    have empty : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have value : a.val=g := by simpa [group_read] using eq
    exact value ▸ a.property

theorem shortcut_electric (x y : G) : (electricDistance (shortcutMarking m P B) P).d x y=(electricDistance m P).d x y := by
  let v := shortcutMarking m P B
  have same : electricGraph v P=electricGraph m P := by
    ext a b
    constructor
    · rintro ⟨ne,old|⟨c,ca,cb⟩⟩
      · rcases shortcut_unit m P B (a⁻¹*b) old with ordinary|⟨⟨i,hi⟩,_⟩
        · exact ⟨ne,Or.inl ordinary⟩
        · refine ⟨ne,Or.inr ⟨representative P i a,rfl,?_⟩⟩
          change representative P i b=representative P i a
          apply congrArg (Coset.mk i)
          exact QuotientGroup.eq.mpr (by simpa using (P i).inv_mem hi)
      · exact ⟨ne,Or.inr ⟨c,ca,cb⟩⟩
    · rintro ⟨ne,old|⟨c,ca,cb⟩⟩
      · exact ⟨ne,Or.inl ((shortcut_shorter m P B _).trans old)⟩
      · exact ⟨ne,Or.inr ⟨c,ca,cb⟩⟩
  exact congrArg (fun E : SimpleGraph G => E.dist x y) same

#print axioms shortcut_electric
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
