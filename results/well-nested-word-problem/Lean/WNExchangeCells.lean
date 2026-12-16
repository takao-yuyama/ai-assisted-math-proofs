import WNExchangeGrid
import Mathlib.Data.List.Nodup

/-! Cutting a grammar mask into the actual cell spellings of a grid word. -/
namespace WellNestedWordProblem.Exchange.Cells
open WellNestedWordProblem.ThreeTree (nsum nsum_cons nsum_nil nsum_const)
open WellNestedWordProblem.ThreeTree.Grammar
open TreeAdjoiningLanguages.IntervalCuts
variable {K R C T : Type}

/-- The traversal encounters each cell once. Split its literal mask according
to the widths of the expanded cell spellings and put the slices back on cells. -/
theorem split_mask (keys : List K) (nd : keys.Nodup) (width : K → Nat) (mask : List Bool)
    (size : mask.length = (keys.map width).sum) :
    ∃ flags : K → List Bool, (∀ j ∈ keys, (flags j).length = width j) ∧ keys.flatMap flags = mask := by
  classical
  induction keys generalizing mask with
  | nil =>
    have emp := List.eq_nil_of_length_eq_zero (by simpa using size)
    exact ⟨fun _ => [], by simp, emp.symm⟩
  | cons j js ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have len : mask.length = width j + (js.map width).sum := by simpa using size
    obtain ⟨f,fl,fe⟩ := ih tail (mask.drop (width j)) (by simp [len])
    let g (a : K) := if a = j then mask.take (width j) else f a
    have eg (a : K) (ha : a∈js) : g a = f a := by
      have h : a ≠ j := fun e => fresh (e ▸ ha)
      simp [g,h]
    refine ⟨g,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · simp [g,len]
      · rw [eg a ht,fl a ht]
    · rw [List.flatMap_cons, List.flatMap_congr eg, fe]
      simp [g]

def route (rows : List R) (order : R → List C) : List (R × C) :=
  rows.flatMap (fun r => (order r).map (fun c => (r,c)))

theorem route_nodup (rows : List R) (order : R → List C) (hr : rows.Nodup)
    (hc : ∀ r ∈ rows, (order r).Nodup) : (route rows order).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro r h; exact (hc r h).map (fun x y e => congrArg Prod.snd e)
  · apply hr.imp
    intro a b h x hx hy
    obtain ⟨_,_,hx⟩ := List.mem_map.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_map.mp hy
    exact h (congrArg Prod.fst (hx.trans hy.symm))

theorem route_read (rows : List R) (order : R → List C) (f : R × C → List T) :
    (route rows order).flatMap f = rows.flatMap (fun r => (order r).flatMap (fun c => f (r,c))) := by
  simp [route,List.flatMap_assoc,List.flatMap_map]

def vote (b : Bool) : Nat := if b then 1 else 0

def markCell (c : T) (u : List T) : List (T×Bool) := (c,true)::u.map (fun a => (a,false))

theorem cell_mass (c : T) (u : List T) : nsum (markCell c u) (fun t => vote t.2) = 1 := by
  simp [nsum,markCell,vote,List.map_map,Function.comp_def]

theorem cell_vote (m : List Bool) (c : T) (u : List T)
    (l : m.length = (markCell c u).length) :
    nsum (m.zip (markCell c u)) (fun x => if x.1 then vote x.2.2 else 0) =
      vote (m.headD false) := by
  have zero (m' : List Bool) (w : List T) :
      nsum (m'.zip (w.map fun a => (a,false))) (fun x => if x.1 then vote x.2.2 else 0) = 0 := by
    induction m' generalizing w with
    | nil => simp [nsum]
    | cons b bs ih =>
      cases w with
      | nil => simp [nsum]
      | cons a as => cases b <;> simp [List.zip,nsum,vote] at ih ⊢ <;> exact ih as
  cases m with
  | nil => simp [markCell] at l
  | cons b bs =>
    cases b <;> simpa [markCell,List.zip,List.zipWith,nsum,vote] using zero bs u

theorem route_mass (rows : List R) (cols : List C) (order : R → List C)
    (perms : ∀ r, (order r).Perm cols) (v : Bool) (bits : R → C → Bool) :
    nsum (route rows order) (fun x => vote (bits x.1 x.2 == v)) = mass rows cols bits v := by
  have head (r : R) (cs : List C) :
      nsum cs (fun c => vote (bits r c == v)) = ((cs.map (bits r)).count v) := by
    induction cs with
    | nil => simp
    | cons c cs ih => rw [nsum_cons,List.map_cons,List.count_cons,ih]; simp [vote,Nat.add_comm]
  have add (r : R) (rr : List R) (cs : List C) :
      mass (r::rr) cs bits v = ((cs.map (bits r)).count v) + mass rr cs bits v := by
    induction cs with
    | nil => simp [mass]
    | cons c cs ih =>
      simp only [mass,List.map_cons,List.sum_cons,columnBits,List.count_cons] at ih ⊢
      omega
  induction rows with
  | nil => simp [route,mass,columnBits]
  | cons r rs ih =>
    rw [add]
    change nsum ((_ ++ route rs order)) _ = _
    rw [nsum_append,ih]
    congr 1
    simpa [nsum,List.map_map,Function.comp_def] using (head r (order r)).trans (((perms r).map _).count_eq v)

theorem route_length (rows : List R) (order : R → List C) (m : Nat)
    (size : ∀ r, (order r).length = m) : (route rows order).length = rows.length*m := by
  induction rows with
  | nil => simp [route]
  | cons r rs ih => simp_all [route,Nat.succ_mul,Nat.add_comm]

theorem grid_mass (keys : List K) (mark : T) (payload : K → List T) :
    nsum (keys.flatMap (fun j => markCell mark (payload j))) (fun t => vote t.2) = keys.length := by
  rw [nsum_flatMap]
  simp only [cell_mass, nsum_const, Nat.mul_one]

theorem zip_cells (keys : List K) (m : K → List Bool) (c : K → List T)
    (width : ∀ j ∈ keys, (m j).length = (c j).length) :
    (keys.flatMap m).zip (keys.flatMap c) = keys.flatMap (fun j => (m j).zip (c j)) := by
  induction keys with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (width j (by simp)),ih (fun j h => width _ (by simp [h]))]

/-- A literal cut of intermediate mark mass in one expanded grid word
separates the full spellings in two vertically adjacent cells. -/
theorem expose {s m k B : Nat} (order : Fin (s+1) → List (Fin m))
    (perms : ∀ r, (order r).Perm (List.finRange m)) (mark : T)
    (payload : Fin (s+1) × Fin m → List T) (mask : List Bool) (pre : Nat)
    (spans : List (Nat × Nat × Nat)) (width : spans.length ≤ k)
    (shape : mask = List.replicate pre false ++ spans.flatMap
        (fun p => List.replicate p.2.1 true ++ List.replicate p.2.2 false))
    (manyRows : 2*k < s+1)
    (inside : 2*B*(2*k*(s+1)) < (s+1)*m) (_outside : 2*(2*k*(s+1)) < (s+1)*m) :
    let keys := route (List.finRange (s+1)) order
    let cell := fun j => markCell mark (payload j)
    let word := keys.flatMap cell
    let selected := nsum (mask.zip word) (fun x => if x.1 then vote x.2.2 else 0)
    mask.length = word.length → (s+1)*m ≤ 2*B*selected → 2*selected ≤ (s+1)*m →
    ∃ (flags : Fin (s+1) × Fin m → List Bool) (c : Fin m) (i : Fin s) (b : Bool),
      keys.flatMap flags = mask ∧ (∀ j ∈ keys, (flags j).length = (cell j).length) ∧
      (∀ r, ∃ b, ∀ z ∈ flags (r,c), z = b) ∧
      (∀ z ∈ flags (i.castSucc,c), z = b) ∧ (∀ z ∈ flags (i.succ,c), z = !b) := by
  intro keys cell word selected len lower upper
  let rs := List.finRange (s+1)
  let cs := List.finRange m
  have kl : keys.length = (s+1)*m := by
    simpa [keys,rs] using route_length rs order m (fun r => (perms r).length_eq.trans List.length_finRange)
  have nd : keys.Nodup := route_nodup rs order (List.nodup_finRange _) (fun r _ =>
    (perms r).nodup_iff.mpr (List.nodup_finRange _))
  have wt : mask.length = (keys.map (fun j => (cell j).length)).sum := by
    simpa only [word,List.length_flatMap] using len
  obtain ⟨flags,hf,all⟩ := split_mask keys nd (fun j => (cell j).length) mask wt
  let bit (r : Fin (s+1)) (c : Fin m) := (flags (r,c)).headD false
  have present (r : Fin (s+1)) (c : Fin m) : (r,c) ∈ keys :=
    List.mem_flatMap.mpr ⟨r,List.mem_finRange _,List.mem_map.mpr
      ⟨c,(perms r).mem_iff.mpr (List.mem_finRange _),rfl⟩⟩
  have marked (r : Fin (s+1)) (c : Fin m) : bit r c ∈ flags (r,c) := by
    have h := hf _ (present r c)
    cases he : flags (r,c) with
    | nil => simp [he,cell,markCell] at h
    | cons b t => simp [bit,he]
  have sel : selected = nsum keys (fun j => vote (bit j.1 j.2)) := by
    dsimp only [selected,word]
    rw [←all,zip_cells keys flags cell hf,nsum_flatMap]
    exact nsum_eq keys (fun j hj => cell_vote _ mark (payload j) (hf j hj))
  have complement : nsum keys (fun j => vote (bit j.1 j.2)) +
      nsum keys (fun j => vote (!(bit j.1 j.2))) = keys.length := by
    rw [← WellNestedWordProblem.ThreeTree.nsum_add,← Nat.mul_one keys.length,←nsum_const]
    apply nsum_eq
    intro j _
    cases bit j.1 j.2 <;> rfl
  have st : mass rs cs bit true = selected := by
    rw [←route_mass rs cs order perms,sel]; simp [keys,rs]
  have sf : mass rs cs bit false + selected = (s+1)*m := by
    rw [←route_mass rs cs order perms,sel,←kl,Nat.add_comm]
    simpa [keys,rs] using complement
  have big : 2*k*(s+1) < selected := by
    by_contra! small; exact (not_lt_of_ge (lower.trans (Nat.mul_le_mul_left (2*B) small))) inside
  obtain ⟨c,i,diff,purity⟩ := WellNestedWordProblem.Exchange.Grid.isolate order perms
    (fun r c => flags (r,c)) bit marked pre spans width
    ((route_read rs order flags).symm.trans (all.trans shape)) manyRows (st ▸ big) (by change 2*k*(s+1) < mass rs cs bit false; omega)
  refine ⟨flags,c,i,bit i.castSucc c,all,hf,fun r => ⟨bit r c,purity r⟩,purity _,?_⟩
  have e : bit i.succ c = !(bit i.castSucc c) := by
    cases he : bit i.succ c <;> cases hf' : bit i.castSucc c <;> simp_all
  exact fun z hz => (purity _ z hz).trans e

/-- Exchange at a fixed grid size. The counting exponent and constant
may be chosen after the dimensions; the separation width is fixed first. -/
def FixedGrid {T:Type} (L:WellNestedMCFG.Language T) (k B s m k₁ D:Nat) : Prop :=
  ∀ {n : Nat} (order : Fin (s+1) → List (Fin m)),
    (∀ r, (order r).Perm (List.finRange m)) → 2*k < s+1 →
    2*B*(2*k*(s+1)) < (s+1)*m → 2*(2*k*(s+1)) < (s+1)*m → 2 ≤ (s+1)*m →
    ∀ (I : Type) [Fintype I] (mark : T) (payload : I → Fin (s+1) × Fin m → List T)
      (weight : I → ℝ), (∀ x, 0 ≤ weight x) → 0 < ∑ x, weight x →
    (∀ x y j, (payload x j).length = (payload y j).length) →
    let keys := route (List.finRange (s+1)) order
    let cell := fun x j => markCell mark (payload x j)
    let word := fun x => keys.flatMap (cell x)
    (∀ x, (word x).length = n) → (∀ x, (word x).map Prod.fst ∈ L) →
    ∃ (E : Finset I) (flags : Fin (s+1) × Fin m → List Bool) (c : Fin m) (i : Fin s) (b : Bool),
      E.Nonempty ∧
      (∑ x, weight x) ≤ (D*((n+1)*((k₁+1)*(((k₁+1)*((n+1)*(n+1))+1)^k₁))) : Nat) *
        (∑ x ∈ E, weight x) ∧
      (∀ x j, j ∈ keys → (flags j).length = (cell x j).length) ∧
      (∀ r, ∃ b, ∀ z ∈ flags (r,c), z = b) ∧
      (∀ z ∈ flags (i.castSucc,c), z = b) ∧ (∀ z ∈ flags (i.succ,c), z = !b) ∧
      (∀ x ∈ E, ∀ y ∈ E, (WellNestedWordProblem.Exchange.Positions.overlay (keys.flatMap flags) (word x) (word y)).map Prod.fst ∈ L)

def GridLaw {T:Type} (L:WellNestedMCFG.Language T) : Prop :=
  ∃k B:Nat,0<k ∧ 0<B ∧ ∀s m:Nat,∃k₁ D:Nat,FixedGrid L k B s m k₁ D

/-- A genuine successful grammar witness supplies a fixed heavy family, its
literal mask and an adjacent separated pair of grid cells simultaneously.
All cell widths are independent of the sample, while their letters may vary. -/
theorem grammar_grid [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ k B D : Nat, 0 < k ∧ 0 < B ∧
    ∀ {s m n : Nat} (order : Fin (s+1) → List (Fin m)),
    (∀ r, (order r).Perm (List.finRange m)) → 2*k < s+1 →
    2*B*(2*k*(s+1)) < (s+1)*m → 2*(2*k*(s+1)) < (s+1)*m → 2 ≤ (s+1)*m →
    ∀ (I : Type) [Fintype I] (mark : T) (payload : I → Fin (s+1) × Fin m → List T)
      (weight : I → ℝ), (∀ x, 0 ≤ weight x) → 0 < ∑ x, weight x →
    (∀ x y j, (payload x j).length = (payload y j).length) →
    let keys := route (List.finRange (s+1)) order
    let cell := fun x j => markCell mark (payload x j)
    let word := fun x => keys.flatMap (cell x)
    (∀ x, (word x).length = n) → (∀ x, (word x).map Prod.fst ∈ L) →
    ∃ (E : Finset I) (flags : Fin (s+1) × Fin m → List Bool) (c : Fin m) (i : Fin s) (b : Bool),
      E.Nonempty ∧
      (∑ x, weight x) ≤ (D*((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k))) : Nat) *
        (∑ x ∈ E, weight x) ∧
      (∀ x j, j ∈ keys → (flags j).length = (cell x j).length) ∧
      (∀ r, ∃ b, ∀ z ∈ flags (r,c), z = b) ∧
      (∀ z ∈ flags (i.castSucc,c), z = b) ∧ (∀ z ∈ flags (i.succ,c), z = !b) ∧
      (∀ x ∈ E, ∀ y ∈ E, (WellNestedWordProblem.Exchange.Positions.overlay (keys.flatMap flags) (word x) (word y)).map Prod.fst ∈ L) := by
  obtain ⟨k,B,D,hk,hB,heavy⟩ := WellNestedWordProblem.Exchange.Positions.heavy_exchange wn
  refine ⟨k,B,D,hk,hB,?_⟩
  intro s m n order perms rows inside outside many I inst mark payload weight pos event uniform
    keys cell word len accepted
  have kl : keys.length = (s+1)*m := by
    simpa [keys] using route_length (List.finRange (s+1)) order m
      (fun r => (perms r).length_eq.trans List.length_finRange)
  have total (x : I) : nsum (word x) (fun t => vote t.2) = (s+1)*m :=
    (grid_mass keys mark (payload x)).trans kl
  obtain ⟨E,mask,pre,spans,nonempty,ml,width,shape,massBound,balanced,swap⟩ :=
    heavy n I word weight pos event len accepted (fun x => (total x) ▸ many)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨p,q⟩ := balanced x hx
  change nsum (word x) (fun t => vote t.2) ≤ _ at p
  change _ ≤ nsum (word x) (fun t => vote t.2) at q
  rw [total] at p q
  obtain ⟨flags,c,i,b,all,hf,pure,first,second⟩ :=
    expose order perms mark (payload x) mask pre spans width shape rows inside outside
      (ml.trans (len x).symm) p q
  refine ⟨E,flags,c,i,b,⟨x,hx⟩,massBound,?_,pure,first,second,?_⟩
  · intro y j hj
    exact (hf j hj).trans (by simp [cell,markCell,uniform x y j])
  · intro a ha b hb
    change keys.flatMap flags = mask at all
    rw [all]
    exact swap a ha b hb

theorem grid_law [Finite T] [Nonempty T] {L:WellNestedMCFG.Language T} (wn:WellNestedMCFG.IsWellNestedMCFL L) :
    GridLaw L := by
  obtain ⟨k,B,D,pk,pB,grid⟩ := grammar_grid wn
  exact ⟨k,B,pk,pB,fun s m=>⟨k,D,fun {n}=>grid (s:=s) (m:=m) (n:=n)⟩⟩

#print axioms grammar_grid
#print axioms expose
#print axioms split_mask
#print axioms route_mass
end WellNestedWordProblem.Exchange.Cells
