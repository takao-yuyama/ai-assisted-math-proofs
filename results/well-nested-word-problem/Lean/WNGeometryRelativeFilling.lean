import WNGeometryElectric
import WNGeometryLoopShortening

/-! A linear number of bounded-perimeter relative faces fills any word
which is trivial in the group. Each step replaces a cyclic subword by a
strictly shorter word with the same value. The alphabet keeps the labels
of the tagged Cayley graph, including coincident group values. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

inductive Tagged (T : Type) (A : Axes G J I) where
  | ordinary (t : T)
  | inverseOrdinary (t : T)
  | peripheral (j : J) (g : G) (inside : Peripheral A j g)

def value (ev : T→G) : Tagged T A → G
  | .ordinary t => ev t
  | .inverseOrdinary t => ι (ev t)
  | .peripheral _ g _ => g

private theorem label_tag (m : Marking ev) (x : G) (l : Tagged T A) : EdgeTag ev A x (x⋆value ev l) := by
  cases l with
  | ordinary t => exact Or.inl ⟨t,rfl⟩
  | inverseOrdinary t =>
    obtain ⟨b,hb⟩ := m.symmetric t
    exact Or.inl ⟨b,by simp [value,hb]⟩
  | peripheral j g h => exact Or.inr ⟨j,g,h,rfl⟩

theorem shortest_tagged (m : Marking ev) (P : Presentation A) (x y : G) :
    ∃ w : List (Tagged T A), w.length=(metric m P).d x y ∧ x⋆read (value ev) w=y := by
  obtain ⟨p,len⟩ := (connected m P).exists_walk_length_eq_dist x y
  have spell {x y : G} (p : (graph m P).Walk x y) :
      ∃ w : List (Tagged T A), w.length=p.length ∧ x⋆read (value ev) w=y := by
    induction p with
    | nil => exact ⟨[],rfl,by simp⟩
    | @cons x u v e p ih =>
      obtain ⟨w,sw,ew⟩ := ih
      obtain ⟨l,eq⟩ : ∃ l : Tagged T A, u=x⋆value ev l := by
        rcases e.2 with ⟨t,eq⟩|⟨j,g,h,eq⟩
        · exact ⟨.ordinary t,eq⟩
        · exact ⟨.peripheral j g h,eq⟩
      exact ⟨l::w,by simp only [List.length_cons,SimpleGraph.Walk.length_cons,sw],by
        simpa only [MullerSchupp.GrammarDifferences.read,←GroupLaw.assoc,←eq] using ew⟩
  obtain ⟨w,sw,ew⟩ := spell p
  exact ⟨w,sw.trans len,ew⟩

private def block (l : Nat→α) (i : Nat) : Nat → List α
  | 0 => []
  | k+1 => block l i k ++ [l (i+k)]

private theorem block_length (l : Nat→α) (i k : Nat) : (block l i k).length=k := by
  induction k with | zero => rfl | succ k ih => simp [block,ih]

private theorem block_add (l : Nat→α) (i n k : Nat) :
    block l i (n+k)=block l i n ++ block l (i+n) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    change block l i (n+k) ++ [l (i+(n+k))] = block l i n ++ (block l (i+n) k ++ [l (i+n+k)])
    rw [ih,List.append_assoc,Nat.add_assoc]

private theorem block_period (l : Nat→α) {n} (period : ∀ i, l (n+i)=l i) (i k : Nat) :
    block l (n+i) k=block l i k := by
  induction k with | zero => rfl | succ k ih => simp only [block,ih,Nat.add_assoc,period]

/-- A bounded face records equality of the two paths' group values and
bounds their total relative perimeter. Rotation costs no face. -/
inductive BoundedFilling (ev : L→G) (K : Nat) : List L → Nat → Prop
  | empty : BoundedFilling ev K [] 0
  | cut (w1 w2 u v tail : List L) {k : Nat} (turn : w2++w1=u++tail)
      (eq : read ev u=read ev v) (perimeter : u.length+v.length≤K)
      (rest : BoundedFilling ev K (v++tail) k) : BoundedFilling ev K (w1++w2) (k+1)

theorem linear_bounded_filling (m : Marking ev) (P : Presentation A) (C : Nat)
    (hyp : Rips.FourPoint (metric m P) C)
    (w : List (Tagged T A)) (null : read (value ev) w=𝟙) :
    ∃ k≤w.length, BoundedFilling (value ev) (4*(C+1)) w k := by
  classical
  generalize hn : w.length=n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases zero : n=0
    · have eq : w=[] := List.eq_nil_of_length_eq_zero (hn.trans zero)
      exact ⟨0,Nat.zero_le _,eq ▸ BoundedFilling.empty⟩
    have pos : 0<n := by omega
    let l (i : Nat) : Tagged T A := w[i%n]'(by rw [hn]; exact Nat.mod_lt _ pos)
    have per (i : Nat) : l (n+i)=l i := by simp [l]
    have original (i : Nat) (hi : i≤n) : block l 0 i=w.take i := by
      induction i with
      | zero => simp [block]
      | succ i rec =>
        rw [block,rec (by omega),List.take_succ_eq_append_getElem (by omega : i<w.length)]
        simp [l,Nat.mod_eq_of_lt (by omega : i<n)]
    have full : block l 0 n=w := by simpa [←hn] using original n (Nat.le_refl _)
    let g (i : Nat) := read (value ev) (block l 0 i)
    have walk (i n : Nat) : g (i+n)=g i⋆read (value ev) (block l i n) := by
      simp only [g,block_add,read_append,Nat.zero_add]
    have period (i : Nat) : g (i+n)=g i := by
      rw [Nat.add_comm,walk n i,show g n=𝟙 by simp [g,full,null]]
      simpa [g] using congrArg (read (value ev)) (block_period l per 0 i)
    have unit (i : Nat) : (metric m P).d (g i) (g (i+1))≤1 := by
      rw [walk i 1]
      simp only [block,List.nil_append,Nat.add_zero,MullerSchupp.GrammarDifferences.read,GroupLaw.mul_one]
      exact tagged_edge_length m P (label_tag m _ _)
    obtain ⟨s,a,hs,positive,an,size,near⟩ := LoopShortening.short_chord (metric m P) C hyp g n pos period unit
    let w1 := block l 0 s
    let w2 := block l s (n-s)
    let u := block l s a
    let tail := block l (s+a) (n-a)
    have wsplit : w=w1++w2 := by
      have b := block_add l 0 s (n-s)
      simpa only [Nat.add_sub_of_le (Nat.le_of_lt hs),Nat.zero_add,full] using b
    have turn : w2++w1=u++tail := by
      have left := block_add l s (n-s) s
      rw [Nat.sub_add_cancel (Nat.le_of_lt hs),Nat.add_sub_of_le (Nat.le_of_lt hs)] at left
      have wrap := block_period l per 0 s
      rw [Nat.add_zero] at wrap
      rw [wrap] at left
      have right := block_add l s a (n-a)
      rw [Nat.add_sub_of_le an] at right
      exact left.symm.trans right
    obtain ⟨v,sv,evv⟩ := shortest_tagged m P (g s) (g (s+a))
    have uv : read (value ev) u=read (value ev) v := by
      have equal := (walk s a).symm.trans evv.symm
      exact (by simpa using congrArg (fun z => ι (g s) ⋆ z) equal)
    have lenu : u.length=a := block_length ..
    have lent : tail.length=n-a := block_length ..
    have length : (v++tail).length<n := by simp only [List.length_append,lent,sv]; omega
    have null' : read (value ev) (v++tail)=𝟙 := by
      rw [wsplit,read_append] at null
      have swap : read (value ev) w2=ι (read (value ev) w1) := MullerSchupp.PathGrowth.inv_unique null
      have rel : read (value ev) (w2++w1)=𝟙 := by simp [read_append,swap]
      rwa [turn,read_append,uv,←read_append] at rel
    obtain ⟨k,small,fill⟩ := ih _ length _ null' rfl
    exact ⟨k+1,by omega,wsplit ▸ BoundedFilling.cut _ _ _ _ _ turn uv (by rw [lenu,sv]; omega) fill⟩

#print axioms linear_bounded_filling
end WellNestedWordProblem.Geometry.Electric
