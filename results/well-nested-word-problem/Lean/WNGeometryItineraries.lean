import WNGeometryPresburger
import WNGroupExponents

/-! Semilinearity of signed-power itineraries with constant factors and
repeated exponent coordinates, including the actual forbidden-coset tests. -/
namespace WellNestedWordProblem.Geometry.Itineraries
open WellNestedWordProblem.Geometry.Relative
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read read_append)
open MullerSchupp.ParentCosets (pow)
open MullerSchupp.CyclicWeightCoordinates (zpow)
variable {G T C J I : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

inductive Atom (G C : Type)
  | constant (g : G)
  | power (g : G) (c : C)

def base : Atom G C → G | .constant g | .power g _ => g

def slot : Atom G C → C ⊕ Unit | .constant _ => .inr () | .power _ c => .inl c

def val (x : C → Nat) : Atom G C → G | .constant g => g | .power g c => pow g (x c)

private theorem pow_one (g : G) : pow g 1 = g := by simp [pow]

private theorem repeated (v : A → G) (a : A) (n : Nat) :
    read v (List.replicate n a) = pow (v a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,MullerSchupp.GrammarDifferences.read,ih,pow,MullerSchupp.ParentCosets.pow_commutes]

private theorem eval_blocks (l : List (Atom G C)) (v : C → Nat) :
    read (fun i : Fin l.length => base l[i])
      (WellNestedWordProblem.BoundedSlices.blocks (fun i => Sum.elim v (fun _ => 1) (slot l[i]))) =
      read (val v) l := by
  let vals := fun i : Fin l.length => base l[i]
  let freq := fun i : Fin l.length => Sum.elim v (fun _ => 1) (slot l[i])
  have per (i : Fin l.length) : pow (vals i) (freq i)=val v l[i] := by
    dsimp [vals,freq]
    cases l[i] with
    | constant g => exact pow_one g
    | power g c => rfl
  have all (is : List (Fin l.length)) :
      read vals (is.flatMap (fun i => List.replicate (freq i) i)) =
      read (val v) (is.map (fun i => l[i])) := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.flatMap_cons,read_append,repeated,per,List.map_cons,MullerSchupp.GrammarDifferences.read,ih]
  have eq := all (List.finRange l.length)
  rw [←List.ofFn_eq_map] at eq
  have idList : List.ofFn (fun i : Fin l.length => l[i]) = l := List.ofFn_getElem (xs:=l)
  rw [idList] at eq
  exact eq

private def coordinate (f : D → B) : (B → Nat) →+ (D → Nat) where
  toFun x := x ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

private def valueAt (i : C) : (C → Nat) →+ Nat where
  toFun f := f i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem equation [Finite C] (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=𝟙}) (l : List (Atom G C)) :
    IsSemilinearSet {v : C → Nat | read (val v) l=𝟙} := by
  classical
  let _ := Fintype.ofFinite C
  let ext := coordinate (fun i : Fin l.length => slot l[i])
  have s := (WellNestedWordProblem.BoundedSlices.word_problem_exponents m wp
    (fun i : Fin l.length => base l[i])).preimage ext
  have c := (IsLinearSet.singleton (1 : Nat)).isSemilinearSet.preimage
    (valueAt (Sum.inr () : C ⊕ Unit))
  have p := (s.inter c).proj
  convert p using 1
  ext v
  change (read (val v) l=𝟙) ↔ ∃ z : Unit → Nat,
    (read (fun i : Fin l.length => base l[i]) (WellNestedWordProblem.BoundedSlices.blocks
      (fun i => Sum.elim v z (slot l[i])))=𝟙) ∧ z ()=1
  constructor
  · intro yes; exact ⟨fun _ => 1,(eval_blocks l v).trans yes,rfl⟩
  · rintro ⟨z,h,one⟩
    have ez : z=fun _ => 1 := by funext u; cases u; exact one
    rw [ez,eval_blocks] at h
    exact h

def inverseAtom : Atom G C → Atom G C
  | .constant g => .constant (ι g)
  | .power g c => .power (ι g) c

private theorem val_inverse (v : C → Nat) (a : Atom G C) : val v (inverseAtom a)=ι(val v a) := by
  cases a with
  | constant _ => rfl
  | power g c => exact MullerSchupp.ParentCosets.pow_inv g _

private theorem reverse_inverse (v : C → Nat) (r : List (Atom G C)) :
    read (val v) (r.reverse.map inverseAtom)=ι(read (val v) r) := by
  induction r with
  | nil => exact MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul (𝟙:G))
  | cons a r ih =>
    simp only [List.reverse_cons,List.map_append,read_append,List.map_cons,List.map_nil,MullerSchupp.GrammarDifferences.read,GroupLaw.mul_one,ih,val_inverse,MullerSchupp.PathGrowth.inv_product]

theorem equality [Finite C] (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=𝟙}) (l r : List (Atom G C)) :
    IsSemilinearSet {v : C → Nat | read (val v) l=read (val v) r} := by
  have p := equation m wp (l++r.reverse.map inverseAtom)
  convert p using 1
  ext v
  change _ ↔ read (val v) _=𝟙
  rw [read_append,reverse_inverse]
  change read (val v) l=read (val v) r ↔ _
  constructor
  · intro eq; rw [eq,GroupLaw.mul_inv]
  · intro eq
    have h := congrArg (fun g => g ⋆ read (val v) r) eq
    simpa [GroupLaw.assoc] using h

def liftAtom (f : C → D) : Atom G C → Atom G D
  | .constant g => .constant g
  | .power g c => .power g (f c)

theorem lift_val (f : C → D) (l : List (Atom G C)) (v : D → Nat) :
    read (val v) (l.map (liftAtom f))=read (val (v∘f)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [liftAtom,val,MullerSchupp.GrammarDifferences.read,ih]

private def signedBase (f : Bool) (g : G) : G := if f then ι g else g

private theorem eval_signed (f : Bool) (g : G) (n : Nat) :
    pow (signedBase f g) n=zpow g (sign f (n:Int)) := by
  cases f with
  | false => rfl
  | true => simpa [signedBase,sign,MullerSchupp.CyclicWeightCoordinates.zpow_neg_nat] using MullerSchupp.ParentCosets.pow_inv g n

def code (A : Axes G J I) (i : C) : Step G J → List (Atom G C)
  | .ordinary g => [.constant g]
  | .peripheral j f r => [.power (signedBase f (A.gen (A.base j))) i, .constant r]

private theorem code_val (A : Axes G J I) (v : C → Nat) (i : C) (s : Step G J) :
    read (val v) (code A i s)=label A s (v i) := by
  cases s <;> simp [code,label,MullerSchupp.GrammarDifferences.read,val,eval_signed]

/-- This hypothesis states that the chosen representatives, with arbitrary
signed powers of their cyclic generator, belong to their peripheral. -/
def SoundReps (A : Axes G J I) (P : Presentation A) : Prop :=
  ∀ j f r, r∈P.reps j → ∀ n, Peripheral A j (label A (.peripheral j f r) n)

theorem peripheral_set [Finite C] (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=𝟙}) (A : Axes G J I)
    (P : Presentation A) (sound : SoundReps A P) (j : J) (l : List (Atom G C)) :
    IsSemilinearSet {v : C → Nat | Peripheral A j (read (val v) l)} := by
  classical
  let piece (f : Bool) (r : G) := {v : C → Nat | ∃ n, read (val v) l=label A (.peripheral j f r) n}
  have sem (f : Bool) (r : G) : IsSemilinearSet (piece f r) := by
    let l' : List (Atom G (C⊕ Unit)) := l.map (liftAtom Sum.inl)
    let r' := code A (.inr () : C⊕Unit) (.peripheral j f r)
    have ext := (equality m wp l' r').proj
    convert ext using 1
    ext v
    change (∃ n, read (val v) l=label A (.peripheral j f r) n) ↔
      ∃ z : Unit → Nat, read (val (Sum.elim v z)) l'=read (val (Sum.elim v z)) r'
    simp only [l',r',lift_val,code_val,Sum.elim_comp_inl,Sum.elim_inr]
    exact ⟨fun ⟨n,h⟩ => ⟨fun _ => n,h⟩,fun ⟨z,h⟩ => ⟨z (),h⟩⟩
  have union : IsSemilinearSet (⋃ f : Bool, ⋃ r ∈ (P.reps j).toFinset, piece f r) :=
    .iUnion (fun f => .biUnion_finset (fun r _ => sem f r))
  convert union using 1
  ext v
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,List.mem_toFinset,piece]
  constructor
  · intro h; obtain ⟨f,r,hr,n,eq⟩ := P.spell j _ h; exact ⟨f,r,hr,n,eq⟩
  · rintro ⟨f,r,hr,n,eq⟩; rw [eq]; exact sound j f _ hr n

private theorem admissible_tail [Finite C] (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=𝟙}) (A : Axes G J I)
    (P : Presentation A) (sound : SoundReps A P) (j : J) (p : List (C × Step G J)) (l : List (Atom G C)) :
    IsSemilinearSet {v : C → Nat | finish A v (read (val v) l) p=𝟙 ∧ allowed A j v (read (val v) l) p} := by
  induction p generalizing l with
  | nil => simpa [finish,allowed] using equation m wp l
  | cons row p ih =>
    obtain ⟨i,s⟩ := row
    have tail := ih (l++code A i s)
    simp only [read_append,code_val] at tail
    change IsSemilinearSet {v | finish A v _ p=𝟙 ∧ (_ ∧ allowed A j v _ p)}
    cases s with
    | ordinary c => simpa [finish,allowed,label] using tail
    | peripheral k f r =>
      by_cases same : k=j
      · subst k
        have both := (peripheral_set m wp A P sound j l).compl.inter tail
        convert both using 1
        ext v
        simp
        tauto
      · simpa [finish,allowed,same] using tail

theorem grammar_relative_balls (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=𝟙}) (A : Axes G J I)
    (P : Presentation A) (sound : SoundReps A P) (big : Powers.BigPowers A.gen) (j : J) (d : Nat) :
    ∃ endpoints : List G, ∀ h, Peripheral A j h →
      (∃ n, n≤d ∧ Detour P j 𝟙 h n) → h∈endpoints := by
  apply finite_relative_balls P big _ j d
  intro k f r q w
  apply Presburger.list_form
  simpa only [code_val,admissible] using
    admissible_tail m wp A P sound k w (code A (0 : Fin (q+1)) (.peripheral k f r))

#print axioms grammar_relative_balls
end WellNestedWordProblem.Geometry.Itineraries
