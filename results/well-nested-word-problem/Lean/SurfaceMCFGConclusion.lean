import SurfaceMCFGInverse
import SurfaceMCFGCover
import SurfaceMCFGDuality
import SurfaceMCFGPerimeter
import ThreeTreeGrammarFormat

/-! Every finite fan-out is transported through an explicit tower of index-two
surface embeddings. The sole external premise is the finite edge-isoperimetric
cut on the high-genus regular tilings. -/
namespace WellNestedWordProblem.SurfaceMCFG

open WellNestedWordProblem.ThreeTree.Grammar (rankCap finite_rank)
open WellNestedWordProblem.ThreeTree.Standard (HasMCFG Production compile_language)
open WellNestedWordProblem.SurfaceMCFG.Inverse (HasAt)
open WellNestedWordProblem.WellNestedInsertion (Rule RawLanguage)

def letters (g : Nat) : List (Letter g) :=
  (List.finRange g).flatMap (fun i => [.a i false,.a i true,.b i false,.b i true])

theorem all_letters (a : Letter g) : a∈letters g := by
  cases a with
  | a i b => apply List.mem_flatMap.mpr; refine ⟨i,List.mem_finRange i,?_⟩; cases b <;> simp
  | b i b => apply List.mem_flatMap.mpr; refine ⟨i,List.mem_finRange i,?_⟩; cases b <;> simp

theorem lift_width (k m : Nat) (low : HasAt k (@Null (m+1))) : HasAt k (@Null (2*m+1)) := by
  have pre := Inverse.inverse_nonempty low (letters _) (letters _) all_letters all_letters (Cayley.letterCode m)
    (fun u eq => by have l := (Cayley.code_length m u).1; simp [eq] at l)
  obtain ⟨N,rs,s,pos,wf,L⟩ := pre
  exact ⟨N,rs,s,pos,wf,fun w => (L w).trans (Cayley.cover_null m w)⟩

theorem tower_width (k m n : Nat) (low : HasAt k (@Null (m+1))) : HasAt k (@Null (2^n*m+1)) := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact low
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
    exact lift_width k (2^n*m) ih

theorem no_width_of_dual_cut {g K : Nat} (pos : 2≤g) (room : 2^(2*K)≤g) (isop : Cells.DualCut g) :
    ¬HasAt K (@Null g) := by
  rintro ⟨N,rs,s,kpos,wf,L⟩
  exact Cells.no_grammar_of_dual_cut (N := N) (rs := rs) (root := s) (K := K)
    ⟨kpos,room,fun p hp => (wf p hp).2,fun p hp => (wf p hp).1,fun w => (L w).mp⟩
    (fun w => (L w).mpr) pos isop

theorem at_of_standard {T : Type} {L : List T→Prop} (t : T) (std : HasMCFG L) : ∃k,HasAt k L := by
  obtain ⟨N,_,rs,s,_,rows,lang⟩ := std
  let raw := rs.map (Production.compile · t)
  refine ⟨rankCap raw,N,raw,s,by unfold rankCap; omega,?_,fun w => (compile_language rs t s w).trans (lang w)⟩
  intro p hp
  refine ⟨?_,finite_rank hp⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact a.compile_linear t (rows a ha)

/-- For a surface of genus at least two, an exact dual Cheeger cut at each
genus in its tower of double covers excludes every ordinary finite MCFG. -/
theorem no_standard_of_tower {m : Nat} (mpos : 0<m)
    (tilings : ∀n,Cells.DualCut (2^n*m+1)) : ¬HasMCFG (@Null (m+1)) := by
  intro std
  obtain ⟨k,low⟩ := at_of_standard (Letter.a (0 : Fin (m+1)) true) std
  let n := 2^(2*k)
  have npos : 0<n := Nat.pow_pos (by decide)
  have room : n≤n*m+1 := by have l := Nat.mul_le_mul_left n mpos; rw [Nat.mul_one] at l; omega
  have nz := Nat.mul_pos npos mpos
  exact no_width_of_dual_cut (by omega : 2≤n*m+1) room (tilings (2*k)) (tower_width k m (2*k) low)

/-- Uniform version stated for every closed orientable genus at least two. -/
theorem no_standard_of_dual_cut (regular : ∀g,2≤g→Cells.DualCut g) (g : Nat) (hyperbolic : 2≤g) :
    ¬HasMCFG (@Null g) := by
  cases g with
  | zero => omega
  | succ m =>
    apply no_standard_of_tower (by omega)
    intro n
    have nz := Nat.pow_pos (n := n) (by decide : 0<2)
    apply regular
    have l := Nat.mul_pos nz (show 0<m by omega)
    omega

#print axioms no_standard_of_dual_cut

end WellNestedWordProblem.SurfaceMCFG
