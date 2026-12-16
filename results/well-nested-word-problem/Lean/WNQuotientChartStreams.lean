import WNQuotientChartSketches
import WNQuotientChartLengths
import WNQuotientSketchCode

/-! Encode port labels and compressed routing trees in preorder, with an
explicit separator after each region. Each structural stream is linear
in the number of regions and uses a fixed finite alphabet. -/
namespace WellNestedWordProblem.Quotient.ChartStreams
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.CompressedRules WellNestedWordProblem.Quotient.Sketch WellNestedWordProblem.Quotient.SketchBounds WellNestedWordProblem.Quotient.SketchCode
  WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.ManyRegions
variable {N T A : Type} {G : Grammar T N}

def delimit : List (List A)→List (Option A)
  | [] => []
  | x::xs => x.map some++none::delimit xs

def undelimit : List (Option A)→List (List A)
  | [] => []
  | none::xs => []::undelimit xs
  | some a::xs => match undelimit xs with | [] => [] | w::ws => (a::w)::ws

private theorem segment (xs : List A) (rest : List (Option A)) : undelimit (xs.map some++none::rest)=xs::undelimit rest := by
  induction xs with | nil => rfl | cons a xs ih => simp [undelimit,ih]

theorem decoded (xs : List (List A)) : undelimit (delimit xs)=xs := by
  induction xs with | nil => rfl | cons x xs ih => simp [delimit,segment,ih]

theorem delimiter_size (xs : List (List A)) : (delimit xs).length=xs.length+(xs.map List.length).sum := by
  induction xs with | nil => rfl | cons x xs ih => simp [delimit,ih]; omega

noncomputable def assign (k B : Nat) (p : Piece G) : Plan := by
  classical exact if yes : Packed k B p then Classical.choose yes else .blank 0

theorem represents {p : Piece G} (yes : Packed k B p) : Rep k B p (assign k B p) := by
  classical
  simpa [assign,yes] using Classical.choose_spec yes

abbrev SymbolCode (k B : Nat) := Fin ((alphabet k B).length+1)
def code (k B : Nat) (t : Token) : SymbolCode k B :=
  ⟨(alphabet k B).idxOf t,Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩

private theorem code_inj {x y : Token} (hx : x∈alphabet k B) (hy : y∈alphabet k B)
    (eq : code k B x=code k B y) : x=y := by
  have same := congrArg Fin.val eq
  change (alphabet k B).idxOf x=(alphabet k B).idxOf y at same
  have ix := List.idxOf_lt_length_of_mem hx
  have iy := List.idxOf_lt_length_of_mem hy
  calc x = (alphabet k B)[(alphabet k B).idxOf x] := (List.getElem_idxOf ix).symm
    _ = (alphabet k B)[(alphabet k B).idxOf y] := by simp [same]
    _ = y := List.getElem_idxOf iy

theorem code_list {z v : Plan} (hz : Checked k B z) (hv : Checked k B v)
    (eq : (emit z).map (code k B)=(emit v).map (code k B)) : z=v := by
  apply injective
  have row (xs ys : List Token) (u : ∀x∈xs,x∈alphabet k B) (v : ∀y∈ys,y∈alphabet k B)
      (he : xs.map (code k B)=ys.map (code k B)) : xs=ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at he
      | cons y ys =>
        obtain ⟨h,t⟩ := List.cons.inj he
        have first := code_inj (u x (by simp)) (v y (by simp)) h
        exact congrArg₂ List.cons first (ih ys (fun a ha=>u a (by simp [ha])) (fun a ha=>v a (by simp [ha])) t)
  exact row _ _ (finite_tokens hz) (finite_tokens hv) eq

def names (rs : List (Piece G)) := delimit (rs.map (fun p => p.root::p.ports))
noncomputable def routes (k B : Nat) (rs : List (Piece G)) :=
  delimit (rs.map (fun p => (emit (assign k B p)).map (code k B)))

theorem names_size (rs : List (Piece G)) : (names rs).length=2*rs.length+MCFG.value holes rs := by
  rw [names,delimiter_size,List.length_map]
  induction rs with | nil => rfl | cons x xs ih => simp only [List.length_cons,List.map_cons,List.sum_cons,MCFG.value_cons,holes] at ih ⊢; omega

theorem routes_size (rs : List (Piece G)) (packed : ∀p∈rs,Packed k B p) :
    (routes k B rs).length≤(B+3)*MCFG.value holes rs+2*rs.length := by
  rw [routes,delimiter_size,List.length_map]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have a := represents (packed r (by simp))
    have sz := size a.valid
    rw [a.holes] at sz
    have tail := ih (fun p hp=>packed p (by simp [hp]))
    simp only [List.map_cons,List.sum_cons,List.length_map,List.length_cons,MCFG.value_cons,Nat.mul_add,Nat.mul_succ,holes] at tail ⊢
    omega

theorem charts_bound {c : Cut G} (ps : ∀p∈pieces (enclose c),Packed k B p) :
    let rs := pieces (enclose c)
    (names rs).length≤3*rs.length ∧ (routes k B rs).length≤(B+5)*rs.length := by
  let rs := pieces (enclose c)
  have upper : MCFG.value holes rs≤rs.length := Nat.le_of_lt (Nat.lt_of_succ_le (edges (sealed c)).le)
  have h := (routes_size rs ps).trans (Nat.add_le_add_right (Nat.mul_le_mul_left (B+3) upper) _)
  change (names rs).length≤3*rs.length ∧ (routes k B rs).length≤(B+5)*rs.length
  rw [names_size]
  exact ⟨by omega,by convert h using 1; ring⟩

#print axioms charts_bound
#print axioms code_list
end WellNestedWordProblem.Quotient.ChartStreams
