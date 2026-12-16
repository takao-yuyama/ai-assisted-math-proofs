import WNPlaneIndependentPowers
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! A shortest group word that vanishes in the target but survives in
the source can be chosen cyclically reduced in syllable indices. We
track its source value through rotations, so cancellation at the seam
cannot turn a genuine kernel witness into a trivial source word. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {I X G : Type} [Group X] [Group G]

def spell (a : I→X) (w : List (I×ℤ)) := (w.map (fun t => a t.1 ^ t.2)).prod

private def adequate {a : I→X} {b : I→G} (w : List (I×ℤ)) := spell a w≠1 ∧ spell b w=1

private theorem joined (a : I→X) (p q : List (I×ℤ)) : spell a (p++q)=spell a p*spell a q := by simp [spell]

private theorem rotate_ok {a : I→X} {b : I→G} {p q : List (I×ℤ)}
    (h : adequate (a:=a) (b:=b) (p++q)) : adequate (a:=a) (b:=b) (q++p) := by
  simp only [adequate,joined] at h ⊢
  exact ⟨fun e => h.1 (mul_eq_one_comm.mp e),mul_eq_one_comm.mp h.2⟩

private theorem combine_pair (a : I→X) (p q : List (I×ℤ)) (i : I) (s t : ℤ) :
    spell a (p++(i,s)::(i,t)::q)=spell a (p++(i,s+t)::q) := by simp [spell,zpow_add,mul_assoc]

private theorem shortest_chain {a : I→X} {b : I→G} {w : List (I×ℤ)} (h : adequate (a:=a) (b:=b) w)
    (minimal : ∀l,adequate (a:=a) (b:=b) l→w.length≤l.length) : w.IsChain (fun x y => x.1≠y.1) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro ⟨i,s⟩ ⟨j,t⟩ p q rfl eq
  change i=j at eq
  subst j
  let l := p++(i,s+t)::q
  have short : adequate (a:=a) (b:=b) l := by
    simpa only [adequate,combine_pair] using h
  have impossible := minimal l short
  simp [l] at impossible

private theorem shortest_circular {a : I→X} {b : I→G} {w : List (I×ℤ)}
    (h : adequate (a:=a) (b:=b) w) (len : 2≤w.length)
    (minimal : ∀l,adequate (a:=a) (b:=b) l→w.length≤l.length) : (w++w).IsChain (fun x y => x.1≠y.1) := by
  have linear := shortest_chain h minimal
  apply linear.append linear
  cases w with
  | nil => simp at len
  | cons x l =>
    have nonempty : l≠[] := by rintro rfl; simp at len
    let p := l.dropLast
    let y := l.getLast nonempty
    have eq : l=p++[y] := (List.dropLast_append_getLast nonempty).symm
    have rotate : adequate (a:=a) (b:=b) (y::x::p) := by
      apply rotate_ok (p:=x::p) (q:=[y])
      simpa only [eq,List.cons_append] using h
    have shortest (l' : List (I×ℤ)) (ok : adequate (a:=a) (b:=b) l') :
        (y::x::p).length≤l'.length := by
      simpa only [eq,List.length_cons,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add,Nat.add_assoc] using minimal l' ok
    have wrap := (List.isChain_cons_cons.mp (shortest_chain rotate shortest)).1
    intro u hu v hv
    have left : u=y := by
      change u∈(x::l).getLast? at hu
      rw [eq,show x::(p++[y])=(x::p)++[y] from rfl,List.getLast?_append_of_ne_nil _ (by simp)] at hu
      simpa [eq_comm] using hu
    have right : v=x := by simpa [eq_comm] using hv
    exact left ▸ right ▸ wrap

theorem cyclic_witness (a : I→X) (b : I→G) (inf : ∀i,¬IsOfFinOrder (b i)) (word : List (I×ℤ))
    (source : spell a word≠1) (target : spell b word=1) :
    ∃w:List (I×ℤ),w≠[] ∧ (∀z∈w,z.2≠0) ∧
      (w++w).IsChain (fun x y => x.1≠y.1) ∧ spell b w=1 := by
  classical
  let bad (n:ℕ) := ∃w:List (I×ℤ),w.length=n ∧ adequate (a:=a) (b:=b) w
  have ex : ∃n,bad n := ⟨word.length,word,rfl,source,target⟩
  obtain ⟨w,len,hw⟩ := Nat.find_spec ex
  have minimum (l) (h : adequate (a:=a) (b:=b) l) : w.length≤l.length := len ▸ Nat.find_min' ex ⟨l,rfl,h⟩
  have nonzero (z:I×ℤ) (hz : z∈w) : z.2≠0 := by
    intro zero
    obtain ⟨p,q,eq⟩ := List.append_of_mem hz
    have shorter : adequate (a:=a) (b:=b) (p++q) := by simpa only [adequate,eq,spell,List.map_append,
      List.prod_append,List.map_cons,List.prod_cons,zero,zpow_zero,one_mul] using hw
    have h := minimum _ shorter
    rw [eq] at h; simp at h
  have two : 2≤w.length := by
    match w with
    | [] => exact False.elim (hw.1 rfl)
    | [z] =>
      have ei := nonzero z (by simp)
      have unit : b z.1 ^ z.2=1 := by simpa [spell] using hw.2
      exact False.elim ((inf _) (isOfFinOrder_iff_zpow_eq_one.mpr ⟨z.2,ei,unit⟩))
    | a::b::l => simp
  exact ⟨w,by rintro rfl; simp at two,nonzero,shortest_circular hw two minimum,hw.2⟩

#print axioms cyclic_witness
end WNPlane.ShortCoset
