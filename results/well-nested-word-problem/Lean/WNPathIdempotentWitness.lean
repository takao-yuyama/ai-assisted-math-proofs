import WNPathWitness
import WNPathFiniteReference
import WNPathCorrectionPolynomial
import WNPathParameterExtension

/-! The arbitrarily branching idempotent node in the factorization forest.
The output reference set and allowed parameter groups are chosen before the
number, ordering, or coefficient values of its children. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G I V T : Type} [Group G] [Finite I] [Finite V] {s : Shape I}

theorem idempotent_witness (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (idem : s*s=s) (S : Set (Gaps s.slots→G))
    (paths : ∀x∈S,∀y∈S,composeIdem idem x y∈S) (v : V→Closure S)
    (N : (i : V)→Subgroup (referenceGroup idem S v i)) (fi : ∀i,(N i).FiniteIndex)
    (pool : Set (Block G)) (finitePool : pool.Finite) (Good : Block G→Prop)
    (oldGood : ∀b∈pool,Good b)
    (newGood : ∀i,∀ [h : Group.FG (N i)],Good (blockOfLoop (referenceGroup idem S v i) (N i))) :
    ∃ R : Set (Gaps s.slots→G),∃ P : Set (Block G), R.Finite ∧ P.Finite ∧ (∀b∈P,Good b) ∧
    ∀ (A : Type) [Finite A] (target : A→Closure S) (a c : A) (p : List A),
      (∀i,Witness S (Set.range (fun j => (v j).val)) pool (target i).val) →
      Witness S R P (act (route (edgeLabel idem S) (target a) (target c) (p.map target)) (target c).val) := by
  classical
  let edge := edgeLabel idem S
  let D := referenceGroup idem S v
  let _ (i : V) : Group.FG (D i) := (Group.fg_iff_subgroup_fg _).mpr (reference_fg idem S v i)
  let _ (i : V) : (N i).FiniteIndex := fi i
  let blocks (i : V) := blockOfLoop (D i) (N i)
  obtain ⟨R,finiteR,refs⟩ := finite_references idem S v N fi
  refine ⟨R,pool∪Set.range blocks,finiteR,finitePool.union (Set.finite_range _),?_,?_⟩
  · rintro b (oldMem|⟨i,rfl⟩)
    · exact oldGood b oldMem
    · exact newGood i
  intro A _ target a c p given
  let F (i : A) := (given i).choose
  have prop (i : A) := (given i).choose_spec
  let old (i : A) := (F i).params
  choose points reached using fun i => (prop i).2.1
  choose w origin using fun i => (prop i).2.2.1
  let i₀ := w a
  let pr := p.map w
  obtain ⟨r,y,baseline,rmem⟩ := refs i₀ (w c) pr
  let B := Bundle.merge (augmented old (D i₀) (N i₀))
  let Avalue (i : A) (h : B.Points) : Closure S :=
    ⟨(F i).value (child old (D i₀) (N i₀) h i),(prop i).1 _⟩
  let z (h : B.Points) := extra old (D i₀) (N i₀) h
  let b₀ : D i₀ := r*y.val
  let pp := p.map Avalue
  let output (h : B.Points) := corrected idem S (Avalue a h) (Avalue c h) (v i₀)
    (pp.map (fun k => k h)) b₀.val r.val (z h).val.val
  have oldPoly (i : A) : tuple B.coord (fun h => (Avalue i h).val) :=
    fun k => child_member old (D i₀) (N i₀) i ((F i).polynomial k)
  let family : Family G (Gaps s.slots) := ⟨B,output,fun k => (mem_iff_expression _ _).mpr
    (correction_expression idem S B.coord (Avalue a) (Avalue c) (v i₀) pp b₀.val r.val
      (fun h => (z h).val.val) (oldPoly a) (oldPoly c) (by
        intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact oldPoly i)
      (extra_member old (D i₀) (N i₀)) k)⟩
  have inc : D i₀≤loopGroup edge (v i₀) := loop_inclusion edge v i₀
  refine ⟨family,fun h => (correction_closed idem S tf m wp paths _ _ (v i₀) _
    ⟨b₀.val,inc b₀.property⟩ ⟨r.val,inc r.property⟩ ⟨(z h).val.val,inc (z h).val.property⟩).1,?_,?_,?_⟩
  · let h : B.Points := assign old (D i₀) (N i₀) points y
    have realizes (i : A) : Avalue i h=target i := Subtype.ext (reached i)
    refine ⟨h,?_⟩
    change corrected idem S _ _ _ _ b₀.val r.val y.val.val=_
    rw [correction_recovers idem S _ _ _ _ _ _ _ (show b₀.val=r.val*y.val.val from rfl)]
    simp only [pp,List.map_map,Function.comp_def,realizes]
  · have refValue (i : A) : Avalue i B.origin=v (w i) := Subtype.ext (origin i).symm
    change corrected idem S (Avalue a B.origin) (Avalue c B.origin) (v i₀)
      (pp.map (fun k => k B.origin)) b₀.val r.val 1∈R
    simp only [pp,List.map_map,Function.comp_def,refValue]
    have r0 := correction_reference idem S (v i₀) (v (w c)) (p.map fun i => v (w i)) r.val
    dsimp only at r0
    have eq0 : route edge (v i₀) (v (w c)) (p.map fun i => v (w i))*(edge (v i₀) (v (w c)))⁻¹=b₀.val := by
      simpa [pr,edge,b₀,List.map_map,Function.comp_def] using baseline
    rw [eq0] at r0
    exact r0.symm ▸ rmem
  · have used := used_blocks old (D i₀) (N i₀)
    intro t ht
    rcases used ht with oldBlock|newBlock
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp oldBlock
      exact Or.inl ((prop i).2.2.2 hi)
    · exact Or.inr ⟨i₀,(Set.mem_singleton_iff.mp newBlock).symm⟩

#print axioms idempotent_witness
end WellNestedWordProblem.PathCoefficients.Families
