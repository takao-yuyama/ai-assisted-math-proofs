import CenterGeometry

/-! Shortest words, finite balls, and lifted geodesic segments. Every
horizontal edge label is taken in the original finite symmetric alphabet. -/
namespace MullerSchupp.CenterGeometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.PathGrowth (WordLength)
open MullerSchupp.GrammarDifferences (read read_append)
open MullerSchupp.HeadSimulation (Word)
variable {G Q T : Type} [GroupLaw G] [GroupLaw Q]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

structure Marking (ev : T → G) where
  letters : List T
  all : ∀ a, a ∈ letters
  symmetric : ∀ a, ∃ b, ev b=ι (ev a)
  generates : ∀ x, ∃ w : Word T, read ev w=x

theorem read_values (ev : T → G) (w : List T) :
    MullerSchupp.GroupComparisons.wordProduct (w.map ev) = read ev w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [MullerSchupp.GroupComparisons.wordProduct,MullerSchupp.GrammarDifferences.read,ih]

theorem Marking.represented {ev : T → G} (m : Marking ev) (w : List T) :
    MullerSchupp.PathGrowth.Represents (m.letters.map ev) (read ev w) w.length := by
  refine ⟨w.map ev,?_,read_values ev w,by simp⟩
  intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨_,m.all _,rfl⟩

theorem Marking.list_symmetric {ev : T → G} (m : Marking ev) :
    ∀ a ∈ m.letters.map ev, ι a ∈ m.letters.map ev := by
  intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨c,eq⟩ := m.symmetric b
  exact List.mem_map.mpr ⟨c,m.all _,eq⟩

theorem Marking.list_generates {ev : T → G} (m : Marking ev) :
    ∀ x, ∃ n, MullerSchupp.PathGrowth.Represents (m.letters.map ev) x n := by
  intro x; obtain ⟨w,rfl⟩ := m.generates x; exact ⟨w.length,m.represented _⟩

noncomputable def Marking.norm {ev : T → G} (m : Marking ev) :=
  WordLength.ofAlphabet (m.letters.map ev) m.list_symmetric m.list_generates

theorem Marking.read_le {ev : T → G} (m : Marking ev) (w : List T) : m.norm.len (read ev w) ≤ w.length :=
  (WordLength.ofAlphabet_shortest _ m.list_symmetric m.list_generates _).2 _ (m.represented w)

theorem Marking.shortest {ev : T → G} (m : Marking ev) (x : G) :
    ∃ w : Word T, read ev w=x ∧ w.length=m.norm.len x := by
  classical
  obtain ⟨vs,mem,rep,size⟩ := (WordLength.ofAlphabet_shortest _ m.list_symmetric m.list_generates x).1
  have lift (l : List G) (all : ∀ a ∈ l, a ∈ m.letters.map ev) : ∃ w : Word T, w.map ev=l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons b l ih =>
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp (all b (by simp))
      obtain ⟨w,rfl⟩ := ih (fun a ha => all _ (by simp [ha]))
      exact ⟨c::w,rfl⟩
  obtain ⟨w,rfl⟩ := lift vs mem
  exact ⟨w,by simpa only [read_values] using rep,by simpa only [Marking.norm,List.length_map] using size⟩

theorem Hom.read (π : Hom G Q) (ev : T → G) (w : Word T) :
    π.map (read ev w) = read (π.map ∘ ev) w := by
  induction w with
  | nil => exact π.unit
  | cons a w ih => simp only [MullerSchupp.GrammarDifferences.read,π.mult,ih,Function.comp_apply]

def Marking.project {ev : T → G} (m : Marking ev) (π : Hom G Q)
    (onto : ∀ y, ∃ x, π.map x=y) : Marking (π.map ∘ ev) where
  letters := m.letters
  all := m.all
  symmetric a := by obtain ⟨b,hb⟩ := m.symmetric a; exact ⟨b,by simp [hb,π.inverse]⟩
  generates y := by
    obtain ⟨x,rfl⟩ := onto y; obtain ⟨w,rfl⟩ := m.generates x
    exact ⟨w,(π.read _ _).symm⟩

def ballWords (letters : List T) : Nat → List (Word T)
  | 0 => [[]]
  | n+1 => [] :: letters.flatMap fun a => (ballWords letters n).map (a :: ·)

theorem ball_contains (xs : List T) (all : ∀ a, a ∈ xs) (n : Nat) {w : List T}
    (short : w.length ≤ n) : w ∈ ballWords xs n := by
  induction n generalizing w with
  | zero => obtain rfl : w=[] := List.eq_nil_of_length_eq_zero (by omega); simp [ballWords]
  | succ n ih =>
    cases w with
    | nil => simp [ballWords]
    | cons a w =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨a,all a,List.mem_map.mpr ⟨w,ih (by simpa using short),rfl⟩⟩

theorem long_geodesic {ev : T → G} (m : Marking ev) (infinite : ∀ xs : List G, ∃ x, x ∉ xs)
    (n : Nat) : ∃ w : Word T, n ≤ w.length ∧ w.length=m.norm.len (read ev w) := by
  obtain ⟨x,away⟩ := infinite ((ballWords m.letters n).map (read ev))
  obtain ⟨w,rfl,short⟩ := m.shortest x
  refine ⟨w,?_,short⟩
  by_cases h : n≤w.length
  · exact h
  · exact False.elim (away (List.mem_map.mpr ⟨w,ball_contains _ m.all _ (by omega),rfl⟩))

theorem segment_upper {ev : T → G} (m : Marking ev) (w : Word T) {i j : Nat}
    (ij : i≤j) : dist m.norm (read ev (w.take i)) (read ev (w.take j)) ≤ j-i := by
  have cat : w.take j = w.take i ++ (w.drop i).take (j-i) := by
    rw [← List.take_add]; congr 1; omega
  rw [cat,read_append,dist_offset]
  exact Nat.le_trans (m.read_le _) (by simp only [List.length_take]; exact Nat.min_le_left _ _)

theorem prefix_minimal {ev : T → G} (m : Marking ev) (w : Word T)
    (short : w.length=m.norm.len (read ev w)) {i : Nat} (hi : i≤w.length) :
    m.norm.len (read ev (w.take i))=i := by
  have top := m.read_le (w.take i)
  have tail := m.read_le (w.drop i)
  have both := m.norm.mult (read ev (w.take i)) (read ev (w.drop i))
  rw [← read_append,List.take_append_drop,← short] at both
  simp only [List.length_drop,List.length_take,Nat.min_eq_left hi] at *
  omega

theorem segment_exact {ev : T → G} (m : Marking ev) (w : Word T)
    (short : w.length=m.norm.len (read ev w)) {i j : Nat} (ij : i≤j) (hj : j≤w.length) :
    dist m.norm (read ev (w.take i)) (read ev (w.take j))=j-i := by
  have hi := prefix_minimal m w short (Nat.le_trans ij hj)
  have last := prefix_minimal m w short hj
  have lower := m.norm.mult (read ev (w.take i)) (ι (read ev (w.take i)) ⋆ read ev (w.take j))
  rw [MullerSchupp.PathGrowth.inv_left',last,hi] at lower
  have upper := segment_upper m w ij
  unfold dist at upper ⊢; omega

/-- An infinite quotient supplies an isometric horizontal segment on any
specified signed interval, together with its one-letter lift and the ambient
upper distance bound on every pair of vertices. -/
theorem lifted_segment {ev : T → G} (m : Marking ev) (π : Hom G Q)
    (onto : ∀ y, ∃ x, π.map x=y) (infinite : ∀ xs : List Q, ∃ x, x ∉ xs)
    (lo hi : Int) :
    ∃ seg : Segment ev lo hi, ∀ i, lo≤i → i≤hi → ∀ j, lo≤j → j≤hi →
      dist (m.project π onto).norm (π.map (seg.lift i)) (π.map (seg.lift j)) = (j-i).natAbs ∧
      dist m.norm (seg.lift i) (seg.lift j) ≤ (j-i).natAbs := by
  let idx (i : Int) := (i-lo).toNat
  let mq := m.project π onto
  obtain ⟨w,length,short⟩ := long_geodesic mq infinite (idx hi)
  let lift (i : Int) := read ev (w.take (idx i))
  have edge (i : Int) (low : lo≤i) (high : i<hi) : ∃ a : T, lift (i+1)=lift i ⋆ ev a := by
    have plus : idx (i+1)=idx i+1 := by dsimp [idx]; omega
    have ok : idx i < w.length := by dsimp [idx] at *; omega
    exact ⟨w[idx i],by simp only [lift,plus,List.take_succ_eq_append_getElem ok,read_append,MullerSchupp.GrammarDifferences.read,GroupLaw.mul_one]⟩
  refine ⟨⟨lift,edge⟩,?_⟩
  have ordered (i j : Int) (low : lo≤i) (ij : i≤j) (high : j≤hi) :
      dist mq.norm (π.map (lift i)) (π.map (lift j)) = (j-i).natAbs ∧
      dist m.norm (lift i) (lift j) ≤ (j-i).natAbs := by
    have comp : idx i≤idx j := by dsimp [idx]; omega
    have bounded : idx j≤w.length := by dsimp [idx] at *; omega
    have diff : (j-i).natAbs=idx j-idx i := by
      have abs := Int.natAbs_of_nonneg (show 0≤j-i by omega)
      dsimp [idx]; omega
    rw [diff]
    exact ⟨by simpa only [lift,π.read] using segment_exact mq w short comp bounded,segment_upper m w comp⟩
  intro i ilo ihi j jlo jhi
  by_cases ij : i≤j
  · exact ordered i j ilo ij jhi
  · have ans := ordered j i jlo (by omega) ihi
    have reverse : (i-j).natAbs=(j-i).natAbs := by rw [show i-j = -(j-i) by omega,Int.natAbs_neg]
    rw [reverse,dist_symm mq.norm,dist_symm m.norm] at ans
    exact ans

end MullerSchupp.CenterGeometry
