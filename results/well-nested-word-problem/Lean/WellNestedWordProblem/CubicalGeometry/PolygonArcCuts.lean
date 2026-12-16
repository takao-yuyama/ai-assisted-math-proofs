import WellNestedWordProblem.CubicalGeometry.PolygonCharges
import WellNestedWordProblem.CubicalGeometry.BalancedPolygon

/-! Cutting tagged geodesic arcs and replacing a chord by its actual unit
edges. The two occurrences of every chord edge have opposite charges. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

noncomputable section
namespace TaggedArc
def reverse (a : TaggedArc m P) : TaggedArc m P where
  path := a.path.rev
  tag i := a.tag (a.path.n-(i+1))
  step i hi := by
    change i<a.path.n at hi
    let k := a.path.n-(i+1)
    have edge := a.step k (by dsimp [k]; omega)
    change TagStep m P (a.path.v (a.path.n-i)) (a.path.v k) (a.tag k)
    rw [show a.path.n-i=k+1 by dsimp [k]; omega]
    cases eq : a.tag k with
    | none => rw [eq] at edge; change (wordDistance m).d _ _ ≤ 1; rw [(wordDistance m).symm]; exact edge
    | some v => rw [eq] at edge; exact ⟨edge.2,edge.1⟩

def front (a : TaggedArc m P) (i : Nat) (hi : i≤a.path.n) : TaggedArc m P where
  path := a.path.pre i hi
  tag := a.tag
  step k hk := a.step k (by change k < i at hk; omega)

def back (a : TaggedArc m P) (i : Nat) (hi : i≤a.path.n) : TaggedArc m P where
  path := a.path.post i hi
  tag k := a.tag (i+k)
  step k hk := by
    change k<a.path.n-i at hk
    exact a.step (i+k) (by omega)

@[simp] theorem reverse_first (a : TaggedArc m P) : a.reverse.path.first=a.path.last := Arc.rev_first _
@[simp] theorem reverse_last (a : TaggedArc m P) : a.reverse.path.last=a.path.first := Arc.rev_last _
@[simp] theorem front_first (a : TaggedArc m P) (i h) : (a.front i h).path.first=a.path.first := rfl
@[simp] theorem front_last (a : TaggedArc m P) (i h) : (a.front i h).path.last=a.path.v i := rfl
@[simp] theorem back_first (a : TaggedArc m P) (i h) : (a.back i h).path.first=a.path.v i := Arc.post_first a.path i h
@[simp] theorem back_last (a : TaggedArc m P) (i h) : (a.back i h).path.last=a.path.last := Arc.post_last a.path i h

theorem whole_front (u : Coset P) (a : TaggedArc m P) (i : Nat) (hi : i≤a.path.n) (h : Whole u a) :
    Whole u (a.front i hi) := by
  intro hit
  have orig : ¬a.avoids u := fun safe => hit (fun _ hk => safe _ (by change _ < i at hk; omega))
  have len := h orig
  have pos : i≠0 := fun e => hit (fun _ hk => by change _ < i at hk; omega)
  change i=1; omega

theorem whole_back (u : Coset P) (a : TaggedArc m P) (i : Nat) (hi : i≤a.path.n) (h : Whole u a) :
    Whole u (a.back i hi) := by
  intro hit
  have orig : ¬a.avoids u := fun safe => hit (fun k hk => safe (i+k) (by change _<a.path.n-i at hk; omega))
  have len := h orig
  have pos : a.path.n-i≠0 := fun e => hit (fun _ hk => by change _<a.path.n-i at hk; omega)
  change a.path.n-i=1; omega

theorem split_charge (u : Coset P) (f : G → ℤ) (a : TaggedArc m P) (i : Nat) (hi : i≤a.path.n) (h : Whole u a) :
    charge u f a=charge u f (a.front i hi)+charge u f (a.back i hi) := by
  classical
  by_cases len : a.path.n=1
  · have opts : i=0 ∨ i=1 := by omega
    rcases opts with rfl|rfl
    · simp [charge,front,back,Arc.pre,Arc.post,len,Arc.first,Arc.last]
    · simp [charge,front,back,Arc.pre,Arc.post,len,Arc.first,Arc.last]
  · have safe : a.avoids u := Classical.byContradiction (fun hit => len (h hit))
    have sf : (a.front i hi).avoids u := fun _ hk => safe _ (by change _ < i at hk; omega)
    have sb : (a.back i hi).avoids u := fun k hk => safe (i+k) (by change _<a.path.n-i at hk; omega)
    have zero (a : TaggedArc m P) (safe : a.avoids u) : charge u f a=0 := by
      have no : ¬(a.path.n=1 ∧ a.tag 0=some u) := fun eq => safe 0 (by omega) eq.2
      simp [charge,no]
    simp [zero _ safe,zero _ sf,zero _ sb]

theorem reverse_charge (u : Coset P) (f : G → ℤ) (a : TaggedArc m P) :
    charge u f a.reverse = -charge u f a := by
  classical
  by_cases len : a.path.n=1
  · by_cases tag : a.tag 0=some u <;> simp [charge,reverse,Arc.rev,len,tag,Arc.first,Arc.last]
  · simp [charge,reverse,Arc.rev,len]

def units (a : TaggedArc m P) (i k : Nat) (stop : i+k≤a.path.n) : List (TaggedArc m P) :=
  match k with
  | 0 => []
  | k+1 => ((a.back i (by omega)).front 1 (by change _≤a.path.n-i; omega)) ::
    units a (i+1) k (by omega)

theorem units_data (a : TaggedArc m P) (i k : Nat) (stop : i+k≤a.path.n) :
    Chain (a.path.v i) (a.path.v (i+k)) (a.units i k stop) ∧
    (a.units i k stop).length=k ∧ ∀e∈a.units i k stop,e.path.n=1 := by
  induction k generalizing i with
  | zero => simp [units,Chain]
  | succ k ih =>
    obtain ⟨linked,len,ones⟩ := ih (i+1) (by omega)
    rw [units]
    refine ⟨⟨by simp,?_⟩,by simp [len],?_⟩
    · simpa [front_last,back,Arc.post,Nat.add_assoc,Nat.add_comm 1 k] using linked
    · intro e mem
      rcases List.mem_cons.mp mem with rfl|hm
      · rfl
      · exact ones _ hm

end TaggedArc

def reverseSides (s : List (TaggedArc m P)) : List (TaggedArc m P) := s.reverse.map TaggedArc.reverse

theorem backwards {x y : G} (s : List (TaggedArc m P)) (h : Chain x y s) : Chain y x (reverseSides s) := by
  induction s generalizing x with
  | nil => simpa [Chain,reverseSides] using h.symm
  | cons a s ih =>
    obtain ⟨st,rest⟩ := h
    simp only [reverseSides,List.reverse_cons,List.map_append,List.map_singleton]
    apply (chain_append _ _).mpr
    exact ⟨a.path.last,ih rest,by simp [Chain,st]⟩

theorem reverse_charges (u : Coset P) (f : G → ℤ) (s : List (TaggedArc m P)) :
    Charges u f (reverseSides s) = -Charges u f s := by
  induction s with
  | nil => simp [reverseSides]
  | cons a s ih =>
    simp [reverseSides,TaggedArc.reverse_charge,←ih,add_comm]

#print axioms TaggedArc.split_charge
#print axioms reverse_charges
end
end WellNestedWordProblem.CubicalGeometry.Depth
