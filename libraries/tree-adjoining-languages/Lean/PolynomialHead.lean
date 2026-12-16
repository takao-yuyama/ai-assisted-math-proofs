import HeadNecessity

namespace TreeAdjoiningLanguages.PolynomialHead

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.HeadLanguage MullerSchupp.CenterGeometry MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.HeadFrames TreeAdjoiningLanguages.IntrinsicWeakGrowth
open MullerSchupp.CheckedPathLanguages (IsContextFree)

variable {G T U : Type} [GroupLaw G] {ev : T → G} {e : U → G}
local notation "𝟙" => GroupLaw.one

/-- Change finite generating sets in the ambient polynomial estimate. -/
theorem change_alphabet (w : MullerSchupp.PathGrowth.WordLength G) (a : Alphabet e)
    (poly : ∃ D d, ∀ r, SmallAt (fun _ : G => True) w D d r) :
    ∃ D d, ∀ r, SmallAt (fun _ : G => True) a.metric D d r := by
  obtain ⟨D,d,all⟩ := poly
  let E := (a.letters.map (fun t => w.len (e t))).sum
  have member_le {ns : List Nat} {n : Nat} (h : n ∈ ns) : n ≤ ns.sum := by
    induction ns with
    | nil => simp at h
    | cons x ns ih => rcases List.mem_cons.mp h with rfl | h <;> simp_all <;> omega
  have letter (t : U) : w.len (e t) ≤ E := member_le (List.mem_map.mpr ⟨t,a.allLetters t,rfl⟩)
  have bound (u : List U) : w.len (read e u) ≤ u.length * E := by
    induction u with
    | nil => simp [MullerSchupp.GrammarDifferences.read,w.unit]
    | cons t u ih =>
      have atHead := letter t
      have mult := w.mult (e t) (read e u)
      simp only [MullerSchupp.GrammarDifferences.read,List.length_cons,Nat.succ_mul]; omega
  refine ⟨D*(E+1)^d,d,?_⟩
  intro r xs distinct members
  have orig := all (r*E) xs distinct (by
    intro x hx
    obtain ⟨u,rfl,hu⟩ := (a.in_ball x r).mp (members x hx).2
    exact ⟨trivial,Nat.le_trans (bound u) (Nat.mul_le_mul_right E hu)⟩)
  have cap : r*E+1 ≤ (E+1)*(r+1) := by rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm E r]; omega
  have grow := Nat.mul_le_mul_left D (Nat.pow_le_pow_left cap d)
  rw [Nat.mul_pow,← Nat.mul_assoc] at grow
  exact Nat.le_trans orig grow

/-- Every difference group of a polynomial-growth ambient group is finitely
generated. The commuting-factor grid then supplies the side condition. -/
theorem cfl (no : TreeAdjoiningLanguages.HeadNecessity.NoDecomposition) (m : Marking ev)
    (tal : IsHeadLanguage (fun w => read ev w = 𝟙))
    (poly : ∃ D d, ∀ r, SmallAt (fun _ : G => True) (TreeAdjoiningLanguages.MarkedHeadTransfer.alphabet m).metric D d r) :
    IsContextFree (fun w => read ev w = 𝟙) := by
  classical
  apply TreeAdjoiningLanguages.HeadNecessity.cfl_of_side no _ m tal
  intro U N _ value h s center a wp base book names cover A
  obtain ⟨D,d,all⟩ := change_alphabet (TreeAdjoiningLanguages.MarkedHeadTransfer.alphabet m).metric a poly
  have generated (P : G → Prop) (which : P = H value base A ∨ P = K value base A) :
      MullerSchupp.PathGrowth.FinitelyGenerated P := by
    apply finitely_generated_of_small (w := a.metric) (D := D) (d := d)
    · intro r
      refine ⟨r,Nat.le_refl r,?_⟩
      intro xs nd inside
      exact all r xs nd (fun x hx => ⟨trivial,(inside x hx).2⟩)
    · exact difference_growth value base book wp.sound names cover a.values
        (fun _ hx => a.symmetric hx) a.represents A P which
  let mark : Marking value := ⟨a.letters,a.allLetters,fun t => ⟨a.bar t,a.inverse t⟩,a.generates⟩
  exact TreeAdjoiningLanguages.CommutingFactorGrid.one_vc_of_fg no center mark (MullerSchupp.HeadLanguage.of_named h s names cover wp)
    (HG value base A) (KG value base A) (generated _ (.inl rfl)) (generated _ (.inr rfl))
    (fun _ x _ y => difference_groups_commute value base wp.sound x y)

end TreeAdjoiningLanguages.PolynomialHead
