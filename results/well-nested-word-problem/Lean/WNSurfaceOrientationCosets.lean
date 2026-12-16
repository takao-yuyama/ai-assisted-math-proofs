import WNSurfaceOrientationCover
import Mathlib.GroupTheory.Index

namespace WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
variable {G:Type} [Group G]

private theorem contains_raw (H:Subgroup G) (p:G) (hp:p∈H) (w:List (G×G))
    (all:∀x∈attach p w,x.1∈H ∧ x.2∈H) : ∀x∈w,x.1∈H ∧ x.2∈H := by
  induction w generalizing p with
  | nil => simp
  | cons z w ih =>
    obtain ⟨a,b⟩ := z
    have h := all _ (List.mem_cons_self ..)
    have undo (x:G) (mem:conj p x∈H) : x∈H := by
      simpa [conj,mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hp) mem) hp
    have v : a∈H ∧ b∈H := ⟨undo _ h.1,undo _ h.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact v
    · exact ih (p*(b*a)) (H.mul_mem hp (H.mul_mem v.2 v.1)) (fun y hy=>all _ (List.mem_cons_of_mem _ hy)) x tail

theorem raw_mem (k:ℕ) (i:Fin k) : (raw k i).1∈(cover k).range ∧ (raw k i).2∈(cover k).range := by
  let J := (cover k).range
  have actual : (List.ofFn (handles k)).map (pairMap (evenPart k).subtype)=attach 1 (List.ofFn (raw k)) := by
    rw [handles_all,map_attach,map_one,frames,List.map_ofFn]; rfl
  have all (v) (mem:v∈attach 1 (List.ofFn (raw k))) : v.1∈J ∧ v.2∈J := by
    rw [←actual] at mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨⟨SurfaceMCFG.Cayley.standard (.inl j),congrArg Subtype.val (orient_value (handles k) (handle_rel k) (.inl j))⟩,
      ⟨SurfaceMCFG.Cayley.standard (.inr j),congrArg Subtype.val (orient_value (handles k) (handle_rel k) (.inr j))⟩⟩
  exact contains_raw J 1 J.one_mem _ all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem square_mem (k:ℕ) : (side k none)^2∈(cover k).range := by
  let J := (cover k).range
  have ins : direct (List.ofFn (raw k))∈J := by
    apply J.list_prod_mem
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact J.mul_mem (raw_mem k i).1 (raw_mem k i).2
  have eq : (side k none)^2*direct (List.ofFn (raw k))=1 := by rw [raw_direct]; exact squares_side k
  rw [eq_inv_of_mul_eq_one_left eq]
  exact J.inv_mem ins

private def tracks (J:Subgroup G) (tick:G→Bool) (unit:tick 1=false) (add:∀x y,tick (x*y)=(tick x^^tick y)) (t:G) : Subgroup G where
  carrier := {g | ∀b:Bool,(if b then t else 1)*g*(if b^^tick g then t else 1)⁻¹∈J}
  one_mem' := by intro b; rw [unit]; cases b <;> simp
  mul_mem' {g h} hg hh := by
    intro b
    have x := J.mul_mem (hg b) (hh (b^^tick g))
    rw [add]
    simpa only [Bool.xor_assoc,mul_assoc,inv_mul_cancel_left] using x
  inv_mem' {g} hg := by
    intro b
    have s : tick g⁻¹=tick g := by
      have e := add g⁻¹ g
      rw [inv_mul_cancel,unit] at e
      cases h:tick g <;> cases hi:tick g⁻¹ <;> rw [h,hi] at e <;> first | rfl | contradiction
    have v := J.inv_mem (hg (b^^tick g))
    rw [s]
    have xx : ((b^^tick g)^^tick g)=b := by cases b <;> cases tick g <;> rfl
    rw [xx,mul_inv_rev,mul_inv_rev,inv_inv] at v
    simpa only [mul_assoc] using v

noncomputable def phase (k:ℕ) (g:Square k) := (schreier k g).flip
theorem phase_one (k:ℕ) : phase k 1=false := by rw [phase,map_one]; rfl
theorem phase_mul (k:ℕ) (x y:Square k) : phase k (x*y)=(phase k x^^phase k y) := by rw [phase,map_mul]; rfl
theorem phase_side (k:ℕ) (i:Option (Fin k)) : phase k (side k i)=true := by rw [phase,record_side]; cases i <;> rfl

theorem range_eq (k:ℕ) : (cover k).range=evenPart k := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩; exact (orientationMap k y).property
  · intro x hx
    let t := side k none
    let J := (cover k).range
    let L := tracks J (phase k) (phase_one k) (phase_mul k) t
    have all (i:Option (Fin k)) : side k i∈L := by
      change ∀b:Bool,(if b then t else 1)*side k i*(if b^^phase k (side k i) then t else 1)⁻¹∈J
      rw [phase_side]
      cases i with
      | none =>
        intro b; cases b with
        | false => simp [t]
        | true => simpa only [t,J,Bool.true_xor,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,inv_one,mul_one,pow_two] using square_mem k
      | some i =>
        intro b
        cases b with
        | false => simpa [t,J,raw] using (raw_mem k i).1
        | true => simpa [t,J,raw] using (raw_mem k i).2
    have membership := PresentedGroup.generated_by (rels k) L all x
    have parity : phase k x=false := hx
    have r := membership false
    change x∈J
    simpa only [parity,Bool.false_xor,Bool.false_eq_true,ite_false,inv_one,one_mul,mul_one] using r

theorem index_two (k:ℕ) : (cover k).range.index=2 := by
  rw [range_eq,Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨side k none,?_,?_⟩
  · change ¬phase k (side k none)=false; rw [phase_side]; decide
  · intro x
    by_cases h:phase k x=false
    · exact Or.inr h
    · left
      change phase k (x*side k none)=false
      rw [phase_mul,phase_side]; cases e:phase k x <;> simp_all

#print axioms range_eq
#print axioms index_two
end WellNestedWordProblem.SurfaceOrientation
