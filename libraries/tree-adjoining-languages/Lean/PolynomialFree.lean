import VirtuallyFreeWords
import MarkedHeadTransfer
import InterchangeCounting

/-! A virtually free group with polynomially bounded marked balls is
virtually cyclic. Positive words on two distinct free generators give
injective binary cubes inside the ambient word metric. -/
namespace TreeAdjoiningLanguages.PolynomialFree

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.FreeWordProblem MullerSchupp.GrammarDifferences MullerSchupp.CenterGeometry
open MullerSchupp.CyclicWeightCoordinates (zpow zpow_add)
variable {G T B : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

private def signs (s : Bool) (xs : List B) : List (Signed B) := xs.map (fun x => (x,s))

private theorem reduced_cons {a : Signed B} {xs : List (Signed B)} (tail : Reduced xs)
    (boundary : ∀ rest, xs ≠ flip a :: rest) : Reduced (a::xs) := by
  rintro ⟨p,c,v,eq⟩
  cases p with
  | nil =>
    have both := List.cons.inj eq
    exact boundary _ (both.1 ▸ both.2)
  | cons h p => exact tail ⟨p,c,v,(List.cons.inj eq).2⟩

private theorem uniform_reduced (s : Bool) (xs : List B) : Reduced (signs s xs) := by
  induction xs with
  | nil => rintro ⟨p,c,v,eq⟩; have := congrArg List.length eq; simp [signs] at this
  | cons x xs ih =>
    apply reduced_cons ih
    intro rest eq
    cases xs with
    | nil => contradiction
    | cons y xs =>
      have same := congrArg Prod.snd (List.cons.inj eq).1
      change s=(!s) at same; cases s <;> contradiction

private theorem negative_prefix (xs : List B) (a : B) (zs : List (Signed B))
    (ok : Reduced ((a,true)::zs)) : Reduced (signs true xs ++ (a,true)::zs) := by
  induction xs with
  | nil => exact ok
  | cons x xs ih =>
    apply reduced_cons ih
    intro rest eq
    cases xs <;> exact Bool.noConfusion (congrArg Prod.snd (List.cons.inj eq).1)

private theorem reverse_signs (xs : List B) : (signs false xs).reverse.map flip=signs true xs.reverse := by
  simp only [signs,List.map_reverse,List.map_map,Function.comp_def,MullerSchupp.FreeWordProblem.flip,Bool.not_false]

private theorem unequal_heads (gen : B → G) (free : FreeOn gen) (a b : B) (ne : a≠b) (u v : List B) :
    read (letter gen) (signs false (a::u)) ≠ read (letter gen) (signs false (b::v)) := by
  intro eq
  let word := (signs false (a::u)).reverse.map flip ++ signs false (b::v)
  have unit : read (letter gen) word=𝟙 := by
    rw [show word=_ from rfl,read_append,MullerSchupp.VirtuallyFreeWords.read_inverse,eq,GroupLaw.inv_mul]
  have shape : word = signs true u.reverse ++ (a,true)::(b,false)::signs false v := by
    dsimp only [word]
    rw [reverse_signs]
    simp [signs]
  have red : Reduced word := by
    rw [shape]; apply negative_prefix; apply reduced_cons (uniform_reduced false (b::v))
    intro rest e; exact ne (congrArg Prod.fst (List.cons.inj e).1).symm
  have lack := congrArg List.length (free word red unit)
  rw [shape] at lack; simp at lack

theorem positive_injective (gen : B → G) (free : FreeOn gen) :
    Function.Injective (fun xs => read (letter gen) (signs false xs)) := by
  intro u
  induction u with
  | nil =>
    intro v eq
    have unit : read (letter gen) (signs false v)=𝟙 := eq.symm
    exact (List.map_eq_nil_iff.mp (free _ (uniform_reduced _ _) unit)).symm
  | cons a u ih =>
    intro vs eq
    cases vs with
    | nil =>
      have no := free _ (uniform_reduced false (a::u)) eq
      contradiction
    | cons b v =>
      by_cases same : a=b
      · subst b
        have cancel := congrArg (fun g => ι(gen a) ⋆ g) eq
        change ι(gen a) ⋆ (gen a ⋆ _) = ι(gen a) ⋆ (gen a ⋆ _) at cancel
        rw [MullerSchupp.PathGrowth.inv_left,MullerSchupp.PathGrowth.inv_left] at cancel
        exact congrArg (a::·) (ih cancel)
      · exact False.elim (unequal_heads gen free a b same u v eq)

private theorem distinct_basis_impossible (m : Marking ev) (D d : Nat)
    (poly : ∀ r, TreeAdjoiningLanguages.IntrinsicWeakGrowth.SmallAt (fun _ : G => True) (TreeAdjoiningLanguages.MarkedHeadTransfer.alphabet m).metric D d r)
    (gen : B → G) (free : FreeOn gen) (a b : B) (different : a≠b) : False := by
  classical
  let metric := (TreeAdjoiningLanguages.MarkedHeadTransfer.alphabet m).metric
  let E := metric.len (gen a)+metric.len (gen b)+1
  have ePos : 0<E := by dsimp [E]; omega
  let choose : Bool → B := fun s => if s then b else a
  have inject : Function.Injective choose := by intro i j eq; cases i <;> cases j <;> simp_all [choose]
  have mapInj : Function.Injective (List.map choose) := by
    intro u
    induction u with
    | nil => intro v eq; exact (List.map_eq_nil_iff.mp eq.symm).symm
    | cons x u ih =>
      intro v eq; cases v with
      | nil => contradiction
      | cons y v =>
        have pair := List.cons.inj eq
        rw [inject pair.1,ih pair.2]
  let value (row : List Bool) := read (letter gen) (signs false (row.map choose))
  have inj : Function.Injective value := fun _ _ eq => mapInj (positive_injective gen free eq)
  have lengthBound (row : List Bool) : metric.len (value row)≤row.length*E := by
    induction row with
    | nil => simp [value,signs,metric.unit]
    | cons bit row ih =>
      have cost : metric.len (gen (choose bit))≤E := by cases bit <;> simp [choose,E] <;> omega
      have total := metric.mult (gen (choose bit)) (value row)
      change metric.len (gen (choose bit) ⋆ value row)≤(row.length+1)*E
      rw [Nat.succ_mul]; omega
  obtain ⟨R₀,beat⟩ := TreeAdjoiningLanguages.IntrinsicWeakGrowth.growth_beats_polynomial E D d ePos
  let n := R₀+1
  have large : R₀ ≤ n*E := Nat.le_trans (by dsimp [n]; omega) (Nat.le_mul_of_pos_right n ePos)
  have exp := beat (n*E) large
  rw [Nat.mul_div_cancel _ ePos] at exp
  have root : n.sqrt≤n := by
    have low := Nat.sqrt_le n
    by_cases zero : n.sqrt=0
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_right n.sqrt (by omega)) low
  have lower := Nat.pow_le_pow_right (by decide : 0<2) (show n.sqrt-1 ≤ n by omega)
  let rows := TreeAdjoiningLanguages.InterchangeCounting.cube n
  have ns : (rows.map value).Nodup := List.pairwise_map.mpr ((TreeAdjoiningLanguages.InterchangeCounting.cube_nodup n).imp
    (fun ne eq => ne (inj eq)))
  have upper := poly (n*E) (rows.map value) ns (by
    intro g hg
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hg
    have size := (TreeAdjoiningLanguages.InterchangeCounting.cube_mem n row).mp hr
    exact ⟨trivial,size ▸ lengthBound row⟩)
  simp only [List.length_map,rows,TreeAdjoiningLanguages.InterchangeCounting.cube_length] at upper
  omega

private theorem cyclic_word (gen : B → G) (z : G) (same : ∀ a, gen a=z) (word : List (Signed B)) :
    ∃ i : Int, read (letter gen) word = zpow z i := by
  induction word with
  | nil => exact ⟨0,rfl⟩
  | cons a rest ih =>
    obtain ⟨i,eq⟩ := ih
    obtain ⟨a,s⟩ := a
    cases s with
    | false => exact ⟨1+i,by rw [zpow_add]; simp [MullerSchupp.GrammarDifferences.read,letter,same,eq,zpow,MullerSchupp.ParentCosets.pow]⟩
    | true =>
      have negOne : zpow z (-1) = ι z := (MullerSchupp.CyclicWeightCoordinates.zpow_neg_nat z 1).trans (congrArg GroupLaw.inv (MullerSchupp.ParentCosets.pow_one z))
      exact ⟨-1+i,by rw [zpow_add,negOne]; simp [MullerSchupp.GrammarDifferences.read,letter,same,eq]⟩

theorem virtually_cyclic (m : Marking ev)
    (poly : ∃ D d, ∀ r, TreeAdjoiningLanguages.IntrinsicWeakGrowth.SmallAt (fun _ : G => True) (TreeAdjoiningLanguages.MarkedHeadTransfer.alphabet m).metric D d r)
    (vf : MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G) : MullerSchupp.CheckedPathLanguages.VirtuallyCyclic (fun _ : G => True) := by
  classical
  obtain ⟨D,d,ball⟩ := poly
  obtain ⟨B,gen,free,rs,cover⟩ := vf
  have single (a b : B) : a=b := Classical.byContradiction (distinct_basis_impossible m D d ball gen free a b)
  obtain ⟨z,same⟩ : ∃ z, ∀ a, gen a=z := by
    by_cases nonempty : Nonempty B
    · obtain ⟨a⟩ := nonempty; exact ⟨gen a,fun b => congrArg gen (single b a)⟩
    · exact ⟨𝟙,fun a => False.elim (nonempty ⟨a⟩)⟩
  refine ⟨z,trivial,rs,fun _ _ => trivial,?_⟩
  intro g _
  obtain ⟨r,hr,w,eq⟩ := cover g
  obtain ⟨i,coord⟩ := cyclic_word gen z same w
  rw [coord] at eq
  refine ⟨r,hr,?_⟩
  cases i with
  | ofNat n => exact ⟨n,Or.inl eq⟩
  | negSucc n => exact ⟨n+1,Or.inr (by simpa only [zpow,MullerSchupp.ParentCosets.pow_inv] using eq)⟩

end TreeAdjoiningLanguages.PolynomialFree

