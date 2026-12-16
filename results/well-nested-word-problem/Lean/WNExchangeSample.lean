import WNExchangeCells
import WNExchangeWord

/-! Uniqueness of the sampled edge selected by the actual grammar mask. -/
namespace WellNestedWordProblem.Exchange.Sample
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Positions

variable {K T G : Type} [Group G]

private theorem overlay_blocks (keys : List K) (flags : K → List Bool) (u v : K → List T)
    (w : ∀ k ∈ keys, (flags k).length = (u k).length)
    (w' : ∀ k ∈ keys, (flags k).length = (v k).length) :
    overlay (keys.flatMap flags) (keys.flatMap u) (keys.flatMap v) =
      keys.flatMap (fun k => overlay (flags k) (u k) (v k)) := by
  induction keys with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons]
    rw [overlay_append _ _ _ _ _ _ (w j (by simp)) (w' j (by simp))]
    rw [ih (fun k hk => w k (by simp [hk])) (fun k hk => w' k (by simp [hk]))]

theorem only_one (e : T → G) (keys : List K) (nd : keys.Nodup)
    (a : K) (mem : a ∈ keys) (u v : K → List T)
    (off : ∀ j ∈ keys, j ≠ a → u j = v j)
    (unit : value e (keys.flatMap u) = value e (keys.flatMap v)) : value e (u a) = value e (v a) := by
  induction keys with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.flatMap_cons,value_append] at unit
    by_cases h : j = a
    · subst j
      have tails : js.flatMap u = js.flatMap v :=
        List.flatMap_congr (fun k hk => off k (by simp [hk]) (fun eq => fresh (eq ▸ hk)))
      rw [tails] at unit
      exact mul_right_cancel unit
    · rw [off j (by simp) h] at unit
      exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
        (fun k hk => off k (by simp [hk])) (mul_left_cancel unit)

private theorem pure_overlay (b : Bool) (mask : List Bool) (u v : List T)
    (w : mask.length = u.length) (w' : mask.length = v.length) (pure : ∀ z ∈ mask, z = b) :
    overlay mask u v = if b then v else u := by
  have he : mask = List.replicate u.length b := by
    rw [←w]
    exact (List.eq_replicate_iff.mpr ⟨rfl,pure⟩)
  rw [he,overlay_constant _ _ _ (w.symm.trans w')]

/-- When only the two opposite cells can have changed, the group value of the
cell wholly inside the mask agrees in the two successful assignments. -/
theorem isolated_cells (e : T → G) (keys : List K) (nd : keys.Nodup)
    (a b : K) (ma : a ∈ keys) (mb : b ∈ keys) (flags : K → List Bool)
    (u v : K → List T) (w : ∀ j ∈ keys, (flags j).length = (u j).length)
    (w' : ∀ j ∈ keys, (flags j).length = (v j).length)
    (t : Bool) (pa : ∀ z ∈ flags a, z=t) (pb : ∀ z ∈ flags b, z= !t)
    (off : ∀ j ∈ keys, j ≠ a → j ≠ b → u j = v j)
    (unit : value e (keys.flatMap u) =
      value e (overlay (keys.flatMap flags) (keys.flatMap u) (keys.flatMap v))) :
    (if t then value e (u a) = value e (v a) else value e (u b) = value e (v b)) := by
  let mixed j := overlay (flags j) (u j) (v j)
  rw [overlay_blocks keys flags u v w w'] at unit
  have fa : mixed a = if t then v a else u a := pure_overlay _ _ _ _ (w _ ma) (w' _ ma) pa
  have fb : mixed b = if !t then v b else u b := pure_overlay _ _ _ _ (w _ mb) (w' _ mb) pb
  have fixed (j : K) (hj : j ∈ keys) (ha : j ≠ a) (hb : j ≠ b) : mixed j = u j := by
    dsimp [mixed]; rw [←off j hj ha hb,overlay_fixed _ _ (w j hj)]
  cases t with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true] at fa fb ⊢
    rw [←fb]
    apply only_one e keys nd b mb u mixed _ unit
    intro j hj jb
    by_cases ja : j = a
    · subst j; exact fa.symm
    · exact (fixed j hj ja jb).symm
  | true =>
    simp only [ite_true,Bool.not_true,Bool.false_eq_true,ite_false] at fa fb ⊢
    rw [←fa]
    apply only_one e keys nd a ma u mixed _ unit
    intro j hj ja
    by_cases jb : j = b
    · subst j; exact fb.symm
    · exact (fixed j hj ja jb).symm

variable {s m : Nat} {U : Type}

abbrev Edge (s m : Nat) := Fin s × Fin m
abbrev Cell (s m : Nat) := Fin (s+1) × Fin m

def incoming : Fin (s+1) → Option (Fin s) := Fin.cases none some
def outgoing : Fin (s+1) → Option (Fin s) := Fin.lastCases none some

theorem incoming_some (r : Fin (s+1)) (i : Fin s) : incoming r = some i ↔ r = i.succ := by
  induction r using Fin.cases with
  | zero => simp [incoming,Ne.symm (Fin.succ_ne_zero i)]
  | succ j => simp [incoming]

theorem outgoing_some (r : Fin (s+1)) (i : Fin s) : outgoing r = some i ↔ r = i.castSucc := by
  induction r using Fin.lastCases with
  | last => simp [outgoing,Fin.ne_of_gt (Fin.castSucc_lt_last _)]
  | cast j => simp [outgoing]

def spelling (f : U → List T) (z : Edge s m → U) (r : Option (Fin s)) (c : Fin m) :=
  r.elim [] (fun i => f (z (i,c)))

def payload (pos neg : U → List T) (z : Edge s m → U) (p : Cell s m) : List T :=
  spelling neg z (incoming p.1) p.2 ++ spelling pos z (outgoing p.1) p.2

private theorem frozen (x y : Edge s m → U) (j : Edge s m)
    (same : ∀ k, k ≠ j → x k = y k) (f : U → List T)
    (r : Option (Fin s)) (c : Fin m) (avoid : ∀ i, r = some i → (i,c) ≠ j) :
    spelling f x r c = spelling f y r c := by
  cases r with
  | none => rfl
  | some i => exact congrArg f (same _ (avoid _ rfl))

@[simp] theorem value_cell (e : T → G) (mark : T) (u : List T) :
    value (fun p : T × Bool => e p.1) (markCell mark u) = e mark * value e u := by
  simp [value,markCell,List.map_map,Function.comp_def]

/-- The vertical edge indexed by (i,c) occurs forwards in one cell and
backwards in the next. For any grammar record separating those cells, its
value is uniquely determined by the other coordinates. -/
theorem edge_forced (e : T → G) (mark : T) (pos neg : U → List T)
    (inject : Function.Injective (fun u => value e (pos u)))
    (rev : ∀ u, value e (neg u) = (value e (pos u))⁻¹)
    (keys : List (Cell s m)) (nd : keys.Nodup) (i : Fin s) (c : Fin m)
    (ma : (i.castSucc,c) ∈ keys) (mb : (i.succ,c) ∈ keys)
    (flags : Cell s m → List Bool) (t : Bool)
    (pa : ∀ z ∈ flags (i.castSucc,c), z=t) (pb : ∀ z ∈ flags (i.succ,c), z= !t)
    (x y : Edge s m → U) (same : ∀ j, j ≠ (i,c) → x j = y j) :
    let u := fun p => markCell mark (payload pos neg x p)
    let v := fun p => markCell mark (payload pos neg y p)
    let E := fun p : T × Bool => e p.1
    (∀ j ∈ keys, (flags j).length = (u j).length) →
    (∀ j ∈ keys, (flags j).length = (v j).length) →
    value E (keys.flatMap u) = value E (overlay (keys.flatMap flags) (keys.flatMap u) (keys.flatMap v)) →
    x (i,c) = y (i,c) := by
  intro u v E w w' unit
  have lo (p : Cell s m) (h : p ≠ (i.succ,c)) :
      spelling neg x (incoming p.1) p.2 = spelling neg y (incoming p.1) p.2 := by
    apply frozen x y (i,c) same
    intro j hr eq
    obtain ⟨rfl,hc⟩ := Prod.mk.inj eq
    exact h (Prod.ext ((incoming_some _ _).mp hr) hc)
  have hi (p : Cell s m) (h : p ≠ (i.castSucc,c)) :
      spelling pos x (outgoing p.1) p.2 = spelling pos y (outgoing p.1) p.2 := by
    apply frozen x y (i,c) same
    intro j hr eq
    obtain ⟨rfl,hc⟩ := Prod.mk.inj eq
    exact h (Prod.ext ((outgoing_some _ _).mp hr) hc)
  have away (p : Cell s m) (_ : p ∈ keys) (a : p ≠ (i.castSucc,c)) (b : p ≠ (i.succ,c)) :
      u p = v p := by
    simp only [u,v,payload,lo p b,hi p a]
  have eq := isolated_cells E keys nd _ _ ma mb flags u v w w' t pa pb away unit
  have ne : (i.castSucc,c) ≠ (i.succ,c) := by
    intro he
    have := congrArg (fun x : Cell s m => x.1.val) he
    simp at this
  apply inject
  cases t with
  | true =>
    have old := lo (i.castSucc,c) ne
    change spelling neg x (incoming i.castSucc) c = _ at old
    dsimp only [spelling] at old
    simpa [E,u,v,payload,outgoing,spelling,old] using eq
  | false =>
    have keep := hi (i.succ,c) (Ne.symm ne)
    change spelling pos x (outgoing i.succ) c = _ at keep
    apply inv_injective
    rw [←rev,←rev]
    dsimp only [spelling] at keep
    simpa [E,u,v,payload,incoming,spelling,keep] using eq

#print axioms edge_forced
#print axioms isolated_cells
end WellNestedWordProblem.Exchange.Sample
