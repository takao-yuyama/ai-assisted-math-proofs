import WNGeometryProperness

/-! Finite balls in the relative metric defined with tagged edges.  The
ordinary generators form a finite symmetric list. Every peripheral has
finitely many representatives for the chosen normal cyclic group. -/
namespace WellNestedWordProblem.Geometry.Relative
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.Powers WellNestedWordProblem.Geometry.Semilinear
variable {G J I : Type} [GroupLaw G] {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

structure Presentation (A : Axes G J I) where
  ordinary : List G
  symmetric : ∀ c ∈ ordinary, ι c∈ordinary
  tags : List J
  allTags : ∀ j, j∈tags
  reps : J → List G
  subgroup : ∀ j, MullerSchupp.PathGrowth.SubgroupPredicate (Peripheral A j)
  spell : ∀ j x, Peripheral A j x →
    ∃ f : Bool, ∃ r∈reps j, ∃ n : Nat, x=label A (.peripheral j f r) n

/-- The forbidden edges are those tagged by j and based in the subgroup j.
Other tags, including an ordinary generator with the very same value, are
legal. -/
inductive Detour (P : Presentation A) (j : J) : G → G → Nat → Prop
  | nil (x) : Detour P j x x 0
  | ordinary {x y n} (c) : c∈P.ordinary → Detour P j (x ⋆ c) y n → Detour P j x y (n+1)
  | peripheral {x y n} (k : J) (h : G) : Peripheral A k h →
      (k=j → ¬ Peripheral A j x) → Detour P j (x ⋆ h) y n → Detour P j x y (n+1)

private theorem Detour.trans {P : Presentation A} {j : J} {x y z n m}
    (p : Detour P j x y n) (q : Detour P j y z m) : Detour P j x z (n+m) := by
  induction p with
  | nil => simpa using q
  | ordinary c hc _ ih => simpa only [Nat.succ_add] using Detour.ordinary c hc (ih q)
  | peripheral k h hh ok _ ih => simpa only [Nat.succ_add] using Detour.peripheral k h hh ok (ih q)

theorem Detour.reverse {P : Presentation A} {j : J} {x y n}
    (p : Detour P j x y n) : Detour P j y x n := by
  induction p with
  | nil x => exact .nil x
  | @ordinary x y n c hc _ ih =>
    have eq : (x ⋆ c) ⋆ ι c=x := by simp [GroupLaw.assoc]
    have last : Detour P j (x ⋆ c) x 1 :=
      .ordinary (ι c) (P.symmetric _ hc) (by rw [eq]; exact .nil _)
    exact ih.trans last
  | @peripheral x y n k h hh ok _ ih =>
    have eq : (x ⋆ h) ⋆ ι h=x := by simp [GroupLaw.assoc]
    have outside : k=j → ¬ Peripheral A j (x ⋆ h) := by
      rintro rfl bad
      have hbad := (P.subgroup k).mult bad ((P.subgroup k).inverse hh)
      exact ok rfl (eq ▸ hbad)
    have last : Detour P j (x ⋆ h) x 1 :=
      .peripheral k (ι h) ((P.subgroup k).inverse hh) outside (by rw [eq]; exact .nil _)
    exact ih.trans last

def shapes (P : Presentation A) : List (Step G J) :=
  P.ordinary.map Step.ordinary ++ P.tags.flatMap (fun j =>
    [false,true].flatMap (fun f => (P.reps j).map (Step.peripheral j f)))

private theorem ordinary_mem (P : Presentation A) (c : G) (hc : c∈P.ordinary) :
    Step.ordinary c∈shapes P := List.mem_append_left _ (List.mem_map.mpr ⟨_,hc,rfl⟩)

private theorem peripheral_mem (P : Presentation A) (j : J) (f : Bool) {r : G} (hr : r∈P.reps j) :
    Step.peripheral j f r∈shapes P := by
  have flag : f∈[false,true] := by cases f <;> simp
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,P.allTags _,List.mem_flatMap.mpr
    ⟨f,flag,List.mem_map.mpr ⟨r,hr,rfl⟩⟩⟩)

private def choices (P : Presentation A) (d : Nat) : List (Fin (d+1) × Step G J) :=
  (List.finRange (d+1)).flatMap fun i => (shapes P).map (fun s => (i,s))

private theorem choice_mem (P : Presentation A) {s : Step G J} (hs : s∈shapes P)
    {d : Nat} (i : Fin (d+1)) : (i,s)∈choices P d :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨s,hs,rfl⟩⟩

def words (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: L.flatMap (fun a => (words L n).map (a::·))

theorem words_mem (L : List α) {d : Nat} {w : List α} (bounds : w.length≤d)
    (ok : ∀ x∈w, x∈L) : w∈words L d := by
  induction d generalizing w with
  | zero => have : w=[] := List.eq_nil_of_length_eq_zero (by omega); simp [this,words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,ok x (by simp),List.mem_map.mpr
        ⟨xs,ih (by simpa using bounds) (fun a ha => ok _ (by simp [ha])),rfl⟩⟩)

/-- A uniformly bounded path has a bounded-length itinerary in a finite
alphabet. Coordinate 0 is reserved for the prefixed peripheral edge; the
remaining coordinates are free for the steps of the path. -/
private theorem encode (P : Presentation A) (j : J) {x y n} (p : Detour P j x y n)
    (d q : Nat) (room : q+n≤d+1) (seed : Vector (Fin (d+1))) :
    ∃ w : List (Fin (d+1) × Step G J), ∃ v : Vector (Fin (d+1)),
      w.length=n ∧ (∀ z∈w, z∈choices P d) ∧
      (∀ i : Fin (d+1), i.val<q → v i=seed i) ∧ finish A v x w=y ∧ allowed A j v x w := by
  induction p generalizing q seed with
  | nil x => exact ⟨[],seed,rfl,by simp,fun _ _ => rfl,rfl,trivial⟩
  | @ordinary x y n c hc p ih =>
    let i : Fin (d+1) := ⟨q,by omega⟩
    obtain ⟨w,v,len,letters,old,endpoint,ok⟩ := ih (q+1) (by omega) seed
    refine ⟨(i,Step.ordinary c)::w,v,by simp [len],?_,fun z hz => old z (by omega),endpoint,?_,ok⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact choice_mem P (ordinary_mem P _ hc) _
      · exact letters _ hz
    · trivial
  | @peripheral x y n k h hh outside p ih =>
    obtain ⟨f,r,hr,t,spelling⟩ := P.spell k h hh
    let s := Step.peripheral k f r
    let i : Fin (d+1) := ⟨q,by omega⟩
    let seed' (z : Fin (d+1)) := if z.val=q then t else seed z
    obtain ⟨w,v,len,letters,old,endpoint,ok⟩ := ih (q+1) (by omega) seed'
    have vi : v i=t := by simpa [seed',i] using old i (by dsimp [i]; omega)
    have moved : x ⋆ label A s (v i) = x ⋆ h := by rw [vi,spelling]
    refine ⟨(i,s)::w,v,by simp [len],?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact choice_mem P (peripheral_mem P k f hr) _
      · exact letters _ hz
    · intro z hz
      rw [old z (by omega)]
      simp [seed',show z.val≠q by omega]
    · simpa only [finish,moved] using endpoint
    · exact ⟨outside,by simpa only [moved] using ok⟩

/-- The forbidden-tag ball of every radius in every peripheral subgroup
has a finite list of vertices. Semilinearity is required only for the actual
closed- and forbidden-coset conditions on finite fixed itineraries. -/
theorem finite_relative_balls (P : Presentation A) (big : BigPowers A.gen)
    (sl : ∀ (j : J) (f : Bool) (r : G) (d : Nat) (w : List (Fin (d+1) × Step G J)),
      Semilinear.Set (admissible A j f r (0 : Fin (d+1)) w)) (j : J) (d : Nat) :
    ∃ endpoints : List G, ∀ h, Peripheral A j h →
       (∃ n, n≤d ∧ Detour P j 𝟙 h n) → h∈endpoints := by
  classical
  let patterns := words (choices P d) d
  let caps (f : Bool) (r : G) (w : List (Fin (d+1) × Step G J)) :=
    Classical.choose (bounded_first A j f r 0 w big (sl j f r d w))
  let ends (f : Bool) (r : G) (w : List (Fin (d+1) × Step G J)) :=
    (List.range (caps f r w + 1)).map (label A (.peripheral j f r))
  refine ⟨[false,true].flatMap (fun f => (P.reps j).flatMap (fun r =>
    patterns.flatMap (ends f r))),?_⟩
  intro h hh reach
  obtain ⟨n,nd,path⟩ := reach
  obtain ⟨f,r,hr,t,spelling⟩ := P.spell j h hh
  obtain ⟨w,v,len,letters,old,endpoint,ok⟩ := encode P j path.reverse d 1 (by omega) (fun _ => t)
  have v0 : v (0 : Fin (d+1))=t := old _ (by simp)
  have prefixEdge : label A (.peripheral j f r) (v 0) = h := by rw [v0,←spelling]
  have valid : admissible A j f r 0 w v := by
    change finish A v _ w=𝟙 ∧ allowed A j v _ w
    rw [prefixEdge]
    exact ⟨endpoint,ok⟩
  have bound := Classical.choose_spec (bounded_first A j f r 0 w big (sl j f r d w)) v valid
  change v 0≤caps f r w at bound
  have inPattern : w∈patterns := words_mem _ (by omega) letters
  have flag : f∈[false,true] := by cases f <;> simp
  exact List.mem_flatMap.mpr ⟨f,flag,List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr
    ⟨w,inPattern,List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),spelling.symm⟩⟩⟩⟩

#print axioms finite_relative_balls
end WellNestedWordProblem.Geometry.Relative
