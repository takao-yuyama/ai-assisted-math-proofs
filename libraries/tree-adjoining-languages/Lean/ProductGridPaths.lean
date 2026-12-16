import CentralGridProof

namespace TreeAdjoiningLanguages.ProductGrid
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation MullerSchupp.CenterGeometry TreeAdjoiningLanguages.KSObstruction TreeAdjoiningLanguages.ScaledWitness TreeAdjoiningLanguages.GridProjection
variable {H K X Y N : Type} [GroupLaw H] [GroupLaw K]
local notation "𝟙" => GroupLaw.one
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv

instance prodLaw : GroupLaw (H × K) where
  one := (𝟙,𝟙)
  mul a b := (a.1 ⋆ b.1, a.2 ⋆ b.2)
  inv a := (ι a.1,ι a.2)
  assoc _ _ _ := Prod.ext (GroupLaw.assoc ..) (GroupLaw.assoc ..)
  one_mul _ := Prod.ext (GroupLaw.one_mul _) (GroupLaw.one_mul _)
  mul_one _ := Prod.ext (GroupLaw.mul_one _) (GroupLaw.mul_one _)
  inv_mul _ := Prod.ext (GroupLaw.inv_mul _) (GroupLaw.inv_mul _)
  mul_inv _ := Prod.ext (GroupLaw.mul_inv _) (GroupLaw.mul_inv _)

def pairLetter (x : X → H) (y : Y → K) : X ⊕ Y → H × K
  | .inl a => (x a,𝟙)
  | .inr b => (𝟙,y b)

def firstProjection {A : Type} [GroupLaw A] (π : Hom H A) : Hom (H × K) A :=
  ⟨fun v => π.map v.1,π.unit,fun a b => π.mult a.1 b.1⟩

def secondProjection {A : Type} [GroupLaw A] (π : Hom K A) : Hom (H × K) A :=
  ⟨fun v => π.map v.2,π.unit,fun a b => π.mult a.2 b.2⟩

private theorem next_letter {x : X → H} {y : Y → K} {l h : Int} (a : Segment x l h) (b : Segment y l h)
    (xsym : ∀ t, ∃ s, x s=ι (x t)) (ysym : ∀ t, ∃ s, y s=ι (y t)) (p q : Point)
    (pbound : l≤p.1 ∧ p.1≤h ∧ l≤p.2 ∧ p.2≤h) (qbound : l≤q.1 ∧ q.1≤h ∧ l≤q.2 ∧ q.2≤h)
    (step : Adjacent p q) :
    ∃ c, (a.lift q.1,b.lift q.2)=(a.lift p.1,b.lift p.2) ⋆ pairLetter x y c := by
  rcases step with ⟨go,level⟩|⟨go,level⟩|⟨level,go⟩|⟨level,go⟩
  · obtain ⟨t,eq⟩ := a.step p.1 pbound.1 (by omega)
    exact ⟨.inl t,Prod.ext (go ▸ eq) (by change b.lift q.2=b.lift p.2 ⋆ 𝟙; simp [level])⟩
  · obtain ⟨t,eq⟩ := a.step q.1 qbound.1 (by omega)
    have back : q.1+1=p.1 := by omega
    rw [back] at eq; obtain ⟨s,es⟩ := xsym t
    refine ⟨.inl s,Prod.ext ?_ ?_⟩
    · change a.lift q.1=a.lift p.1 ⋆ x s
      simp [eq,es,GroupLaw.assoc]
    · change b.lift q.2=b.lift p.2 ⋆ 𝟙; simp [level]
  · obtain ⟨t,eq⟩ := b.step p.2 pbound.2.2.1 (by omega)
    exact ⟨.inr t,Prod.ext (by change a.lift q.1=a.lift p.1 ⋆ 𝟙; simp [level]) (go ▸ eq)⟩
  · obtain ⟨t,eq⟩ := b.step q.2 qbound.2.2.1 (by omega)
    have back : q.2+1=p.2 := by omega
    rw [back] at eq; obtain ⟨s,es⟩ := ysym t
    refine ⟨.inr s,Prod.ext ?_ ?_⟩
    · change a.lift q.1=a.lift p.1 ⋆ 𝟙; simp [level]
    · change b.lift q.2=b.lift p.2 ⋆ y s
      simp [eq,es,GroupLaw.assoc]

/-- A word over the two original factor alphabets follows the lifted pair of
segments exactly, one letter per refined step. Its product is the identity
already in the abstract direct product. -/
theorem closed_word {x : X → H} {y : Y → K} {lo hi : Int} (a : Segment x lo hi) (b : Segment y lo hi)
    (xsym : ∀ t, ∃ s, x s=ι (x t)) (ysym : ∀ t, ∃ s, y s=ι (y t))
    (walk : Nat → Point) (L : Nat)
    (bounds : ∀ n, n≤L → lo≤(walk n).1 ∧ (walk n).1≤hi ∧ lo≤(walk n).2 ∧ (walk n).2≤hi)
    (step : ∀ n, n<L → Adjacent (walk n) (walk (n+1))) (closed : walk L=walk 0) :
    ∃ w, w.length=L ∧ read (pairLetter x y) w=𝟙 ∧ ∀ n, n≤L →
      (a.lift (walk 0).1,b.lift (walk 0).2) ⋆ read (pairLetter x y) (w.take n)=
      (a.lift (walk n).1,b.lift (walk n).2) := by
  classical
  let v := fun n => (a.lift (walk n).1,b.lift (walk n).2)
  have edge (n : Nat) (hn : n<L) := next_letter a b xsym ysym (walk n) (walk (n+1))
    (bounds n (by omega)) (bounds _ (by omega)) (step n hn)
  let word (n : Nat) (hn : n≤L) :=
    (List.finRange n).map fun i => (edge i.val (by omega)).choose
  have walkPrefix (n : Nat) (hn : n≤L) : v 0 ⋆ read (pairLetter x y) (word n hn)=v n := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      have h₁ : n<L := by omega
      have add : word (n+1) hn = word n (by omega) ++ [(edge n h₁).choose] := by
        simp [word,List.finRange_succ_last,List.map_map,Function.comp_def]
      rw [add,read_append,← GroupLaw.assoc,ih (by omega)]
      simpa [MullerSchupp.GrammarDifferences.read,v] using (edge n h₁).choose_spec.symm
  refine ⟨word L (by omega),by simp [word],?_,?_⟩
  · have e := congrArg (fun v' => ι (v 0) ⋆ v') (walkPrefix L (by omega))
    rw [show v L=v 0 from congrArg (fun p : Point => (a.lift p.1,b.lift p.2)) closed] at e
    simpa [MullerSchupp.PathGrowth.inv_left] using e
  · intro n hn
    have take : (word L (by omega)).take n = word n hn := by
      apply List.ext_getElem
      · simp [word,Nat.min_eq_left hn]
      · intro i hi hj; simp [word]
    rw [take]; exact walkPrefix n hn

end TreeAdjoiningLanguages.ProductGrid
