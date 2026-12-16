import WNGraphManyEnds
import Mathlib.Data.Int.Interval

/-! A connected graph with finitely many vertices in each integer
layer and translation-invariant adjacency has connected tails past
every finite obstacle. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {Q : Type} (D : SimpleGraph (ℤ × Q))

private abbrev shiftIntegerLayer (n : ℤ)
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2)) :
    D →g D where
  toFun x := (n+x.1,x.2)
  map_rel' := shift n

/-- The vertices in a finite band of a finite-width strip form a finite set. -/
theorem finite_integer_band [Finite Q] (lo hi : ℤ) :
    {x : ℤ × Q | lo ≤ x.1 ∧ x.1 ≤ hi}.Finite :=
  ((finite_Icc lo hi).prod (Set.toFinite (univ : Set Q))).subset
    (fun _ h => ⟨h,mem_univ _⟩)

private theorem exists_integer_band_bound {F : Set (ℤ × Q)} (small : F.Finite) :
    ∃ L : ℤ, 0 ≤ L ∧ ∀ x ∈ F, -L ≤ x.1 ∧ x.1 ≤ L := by
  classical
  let N := small.toFinset.sup (fun x : ℤ × Q => x.1.natAbs)
  refine ⟨N,Int.natCast_nonneg _,fun x hx => ?_⟩
  have bound : x.1.natAbs ≤ N := Finset.le_sup
    (f := fun x : ℤ × Q => x.1.natAbs) (small.mem_toFinset.mpr hx)
  omega

/-- A translated family of finitely many walks connects any two
vertices while staying within a uniformly enlarged height interval. -/
theorem exists_integer_height_bound_for_walks [Finite Q] [Nonempty Q]
    (connected : D.Preconnected)
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2)) :
    ∃ L : ℤ, 0 ≤ L ∧ ∀ x y : ℤ × Q, ∃ w : D.Walk x y,
      ∀ z ∈ w.support, min x.1 y.1 - L ≤ z.1 ∧ z.1 ≤ max x.1 y.1 + L := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let o : Q := Classical.choice inferInstance
  let toBase (q : Q) : D.Walk (0,q) (0,o) := (connected _ _).some
  let period : D.Walk (0,o) (1,o) := (connected _ _).some
  let F := period.support.toFinset ∪ Finset.univ.biUnion (fun q : Q => (toBase q).support.toFinset)
  obtain ⟨L,nonnegative,bound⟩ := exists_integer_band_bound F.finite_toSet
  have onPeriod (z : ℤ × Q) (hz : z ∈ period.support) : -L ≤ z.1 ∧ z.1 ≤ L :=
    bound z (Finset.mem_union_left _ (List.mem_toFinset.mpr hz))
  have onRoute (q : Q) (z : ℤ × Q) (hz : z ∈ (toBase q).support) : -L ≤ z.1 ∧ z.1 ≤ L :=
    bound z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_univ _,List.mem_toFinset.mpr hz⟩))
  let T := fun n : ℤ => shiftIntegerLayer D n shift
  have translate {x y : ℤ × Q} (w : D.Walk x y)
      (bounded : ∀ z ∈ w.support, -L ≤ z.1 ∧ z.1 ≤ L) (n : ℤ) :
      ∃ w' : D.Walk (n+x.1,x.2) (n+y.1,y.2), ∀ z ∈ w'.support, n-L ≤ z.1 ∧ z.1 ≤ n+L := by
    refine ⟨w.map (T n),?_⟩
    intro z hz
    have hz' : z ∈ (w.map (T n)).support := hz
    rw [Walk.support_map] at hz'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz'
    have limits := bounded u hu
    change n-L ≤ n+u.1 ∧ n+u.1 ≤ n+L
    omega
  have step (i : ℤ) : ∃ w : D.Walk (i,o) (i+1,o),
      ∀ z ∈ w.support, i-L ≤ z.1 ∧ z.1 ≤ i+L := by
    obtain ⟨w,hw⟩ := translate period onPeriod i
    exact ⟨w.copy (Prod.ext (add_zero i) rfl) rfl,by simpa only [Walk.support_copy] using hw⟩
  have intoBase (i : ℤ) (q : Q) : ∃ w : D.Walk (i,q) (i,o),
      ∀ z ∈ w.support, i-L ≤ z.1 ∧ z.1 ≤ i+L := by
    obtain ⟨w,hw⟩ := translate (toBase q) (onRoute q) i
    exact ⟨w.copy (Prod.ext (add_zero i) rfl) (Prod.ext (add_zero i) rfl),
      by simpa only [Walk.support_copy] using hw⟩
  have along (i : ℤ) (n : ℕ) : ∃ w : D.Walk (i,o) (i+(n : ℤ),o),
      ∀ z ∈ w.support, i-L ≤ z.1 ∧ z.1 ≤ i+n+L := by
    induction n with
    | zero =>
      have eq : i = i + ((0 : ℕ) : ℤ) := by omega
      refine ⟨(Walk.nil : D.Walk (i,o) (i,o)).copy rfl (Prod.ext eq rfl),fun z hz => ?_⟩
      rw [Walk.support_copy] at hz
      have eq : z = (i,o) := by simpa using hz
      subst z
      change i-L ≤ i ∧ i ≤ i+((0 : ℕ) : ℤ)+L
      omega
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨u,hu⟩ := step (i+n)
      rw [Int.natCast_succ,← add_assoc]
      refine ⟨w.append u,fun z hz => ?_⟩
      rcases (Walk.mem_support_append_iff w u).mp hz with left | right
      · have limits := hw z left
        omega
      · have limits := hu z right
        omega
  have forwards (x y : ℤ × Q) (ordered : x.1 ≤ y.1) :
      ∃ w : D.Walk x y, ∀ z ∈ w.support, x.1-L ≤ z.1 ∧ z.1 ≤ y.1+L := by
    obtain ⟨i,q⟩ := x
    obtain ⟨j,r⟩ := y
    change i ≤ j at ordered
    obtain ⟨left,hl⟩ := intoBase i q
    obtain ⟨right,hr⟩ := intoBase j r
    have index : i + ((j-i).toNat : ℤ) = j := by omega
    have between := along i (j-i).toNat
    rw [index] at between
    obtain ⟨middle,hm⟩ := between
    refine ⟨(left.append middle).append right.reverse,fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hz
    rcases hz with (h | h) | h
    · have limits := hl z h
      omega
    · exact hm z h
    · have limits := hr z h
      omega
  refine ⟨L,nonnegative,fun x y => ?_⟩
  rcases le_total x.1 y.1 with ordered | ordered
  · simpa only [min_eq_left ordered,max_eq_right ordered] using forwards x y ordered
  · obtain ⟨w,hw⟩ := forwards y x ordered
    refine ⟨w.reverse,fun z hz => ?_⟩
    rw [Walk.support_reverse,List.mem_reverse] at hz
    simpa only [min_eq_right ordered,max_eq_left ordered] using hw z hz

/-- Sufficiently far out in either direction, any two vertices can be
joined while avoiding the specified finite obstacle. -/
theorem exists_integer_tails_avoiding [Finite Q] [Nonempty Q]
    (connected : D.Preconnected)
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2))
    {F : Set (ℤ × Q)} (small : F.Finite) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ x y : ℤ × Q,
      ((R ≤ x.1 ∧ R ≤ y.1) ∨ (x.1 ≤ -R ∧ y.1 ≤ -R)) →
      ∃ w : D.Walk x y, ∀ z ∈ w.support, z ∉ F := by
  obtain ⟨L,nonnegative,walk⟩ := exists_integer_height_bound_for_walks D connected shift
  obtain ⟨B,bpos,bound⟩ := exists_integer_band_bound small
  let R := B+L+1
  refine ⟨R,by dsimp [R]; omega,fun x y direction => ?_⟩
  obtain ⟨w,stays⟩ := walk x y
  refine ⟨w,fun z hz inF => ?_⟩
  have obs := bound z inF
  have onWalk := stays z hz
  dsimp [R] at direction
  rcases direction with ⟨first,last⟩ | ⟨first,last⟩
  · have lo := le_min first last
    omega
  · have hi := max_le first last
    omega

/-- Edges in a locally finite strip have uniformly bounded integer
displacement. It suffices to inspect the neighbors of the zero layer. -/
theorem exists_integer_adj_bound [Finite Q] [D.LocallyFinite]
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2)) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ {x y : ℤ × Q}, D.Adj x y → -B ≤ y.1-x.1 ∧ y.1-x.1 ≤ B := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let F := Finset.univ.biUnion (fun q : Q => D.neighborFinset (0,q))
  obtain ⟨B,nonnegative,bound⟩ := exists_integer_band_bound F.finite_toSet
  refine ⟨B,nonnegative,fun {x y} adjacent => ?_⟩
  have shifted := shift (-x.1) adjacent
  rw [neg_add_cancel,neg_add_eq_sub] at shifted
  exact bound (y.1-x.1,y.2) (Finset.mem_biUnion.mpr
    ⟨x.2,Finset.mem_univ _,(D.mem_neighborFinset _ _).mpr shifted⟩)

/-- After any finite vertex deletion every infinite component contains
one of the two tails. A deletion may leave both tails in the same component. -/
theorem infinite_components_contain_integer_tail [Finite Q] [Nonempty Q]
    (connected : D.Preconnected)
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2))
    {F : Set (ℤ × Q)} (small : F.Finite) :
    ∃ (R : ℤ) (Cplus Cminus : D.ComponentCompl F),
      (∀ x : ℤ × Q, R ≤ x.1 → x ∈ Cplus) ∧
      (∀ x : ℤ × Q, x.1 ≤ -R → x ∈ Cminus) ∧
      ∀ C : D.ComponentCompl F, C.supp.Infinite → C = Cplus ∨ C = Cminus := by
  obtain ⟨R,nonnegative,tails⟩ := exists_integer_tails_avoiding D connected shift small
  let o : Q := Classical.choice inferInstance
  have positive (x : ℤ × Q) (high : R ≤ x.1) :
      ∃ w : D.Walk (R,o) x, ∀ z ∈ w.support, z ∉ F := tails (R,o) x (Or.inl ⟨le_rfl,high⟩)
  have negative (x : ℤ × Q) (low : x.1 ≤ -R) :
      ∃ w : D.Walk (-R,o) x, ∀ z ∈ w.support, z ∉ F := tails (-R,o) x (Or.inr ⟨le_rfl,low⟩)
  obtain ⟨w,avoidW⟩ := positive (R,o) le_rfl
  obtain ⟨u,avoidU⟩ := negative (-R,o) le_rfl
  have outP : (R,o) ∉ F := avoidW _ w.start_mem_support
  have outM : (-R,o) ∉ F := avoidU _ u.start_mem_support
  let Cplus := D.componentComplMk outP
  let Cminus := D.componentComplMk outM
  have inComp {x y : ℤ × Q} (out : x ∉ F) (p : D.Walk x y)
      (avoid : ∀ z ∈ p.support, z ∉ F) : y ∈ D.componentComplMk out := by
    refine ⟨avoid _ p.end_mem_support,(ConnectedComponent.eq.mpr ?_).symm⟩
    exact ⟨p.induce Fᶜ avoid⟩
  have plus (x : ℤ × Q) (high : R ≤ x.1) : x ∈ Cplus := by
    obtain ⟨p,stay⟩ := positive x high
    exact inComp outP p stay
  have minus (x : ℤ × Q) (low : x.1 ≤ -R) : x ∈ Cminus := by
    obtain ⟨p,stay⟩ := negative x low
    exact inComp outM p stay
  refine ⟨R,Cplus,Cminus,plus,minus,fun C infinite => ?_⟩
  by_contra notTail
  apply infinite ((finite_integer_band (-R) R).subset ?_)
  intro x hx
  obtain ⟨hxF,hxC⟩ := (ComponentCompl.mem_supp_iff (C := C)).mp hx
  have hit {A : D.ComponentCompl F} (hxA : x ∈ A) : C = A := by
    obtain ⟨_,named⟩ := ComponentCompl.mem_supp_iff.mp hxA
    exact hxC.symm.trans named
  change -R ≤ x.1 ∧ x.1 ≤ R
  constructor
  · by_contra low
    exact notTail (Or.inr (hit (minus x (by omega))))
  · by_contra high
    exact notTail (Or.inl (hit (plus x (by omega))))

/-- An integer strip with connected tails in both directions has at most two ends. -/
theorem integer_strip_has_at_most_two_ends [Finite Q] [Nonempty Q] [D.LocallyFinite]
    (connected : D.Preconnected)
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2)) :
    ¬ ∃ e : Fin 3 → D.end, Function.Injective e := by
  rw [end_family_iff_infinite_complement_components connected]
  rintro ⟨F,C,injective,infinite⟩
  obtain ⟨_,A,B,_,_,classify⟩ := infinite_components_contain_integer_tail D connected shift F.finite_toSet
  rcases classify (C 0) (infinite 0) with h₀ | h₀ <;>
    rcases classify (C 1) (infinite 1) with h₁ | h₁ <;>
    rcases classify (C 2) (infinite 2) with h₂ | h₂ <;>
    first
    | exact (show (0 : Fin 3) ≠ 1 by decide) (injective (h₀.trans h₁.symm))
    | exact (show (0 : Fin 3) ≠ 2 by decide) (injective (h₀.trans h₂.symm))
    | exact (show (1 : Fin 3) ≠ 2 by decide) (injective (h₁.trans h₂.symm))

/-- The sign of the integer coordinate defines a finite cut. -/
theorem integer_strip_finite_cut [Finite Q] [Nonempty Q] [D.LocallyFinite]
    (shift : ∀ (n : ℤ) {x y : ℤ × Q}, D.Adj x y → D.Adj (n+x.1,x.2) (n+y.1,y.2)) :
    FiniteCut D {x : ℤ × Q | 0 ≤ x.1} := by
  let o : Q := Classical.choice inferInstance
  obtain ⟨B,nonnegative,bound⟩ := exists_integer_adj_bound D shift
  have left : Function.Injective (fun n : ℕ => ((n : ℤ),o)) := by
    intro n k eq
    exact Int.natCast_inj.mp (congrArg Prod.fst eq)
  have right : Function.Injective (fun n : ℕ => (-(n : ℤ)-1,o)) := by
    intro n k eq
    have first := congrArg Prod.fst eq
    change -(n : ℤ)-1 = -(k : ℤ)-1 at first
    omega
  refine ⟨(infinite_range_of_injective left).mono ?_,(infinite_range_of_injective right).mono ?_,
    (finite_integer_band (-B) B).subset ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact Int.natCast_nonneg n
  · rintro _ ⟨n,rfl⟩
    change ¬ 0 ≤ -(n : ℤ)-1
    omega
  · rintro x ⟨y,adj,opposite⟩
    have step := bound adj
    change ¬ (0 ≤ x.1 ↔ 0 ≤ y.1) at opposite
    change -B ≤ x.1 ∧ x.1 ≤ B
    by_cases pos : 0 ≤ x.1
    · have neg : ¬ 0 ≤ y.1 := fun h => opposite (iff_of_true pos h)
      omega
    · have posY : 0 ≤ y.1 := by_contra fun h => opposite (iff_of_false pos h)
      omega

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.exists_integer_tails_avoiding
#print axioms WellNestedWordProblem.GraphEnds.exists_integer_adj_bound
#print axioms WellNestedWordProblem.GraphEnds.integer_strip_has_at_most_two_ends
#print axioms WellNestedWordProblem.GraphEnds.integer_strip_finite_cut
