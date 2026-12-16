import SurfaceMCFGPump

/-! Rational right endpoint of the slope spectrum, proved by pruning and
repeating small binary-tree contexts; no semilinearity theorem is assumed. -/

namespace WellNestedWordProblem.SurfaceMCFG.Binary
open TreeAdjoiningLanguages.HeadFiniteFibers

/-- The fraction with numerator r.cost and positive denominator r.len is an upper bound. -/
def Dom (r p : Point) : Prop := p.cost*(r.len : Int)≤r.cost*(p.len : Int)

def Upper (s : Point→Prop) (r : Point) : Prop := ∀p,s p→Dom r p

def RationalSup (s : Point→Prop) : Prop :=
  ∃r,0<r.len ∧ Upper s r ∧ ∀u,0<u.len→Upper s u→Dom u r

theorem Dom.refl (q : Point) : Dom q q := Int.le_refl _

theorem Dom.trans {r q p : Point} (rq : Dom r q) (qp : Dom q p) (pos : 0<q.len) : Dom r p := by
  unfold Dom at *
  have a := Int.mul_le_mul_of_nonneg_right rq (show 0≤(p.len : Int) by omega)
  have b := Int.mul_le_mul_of_nonneg_right qp (show 0≤(r.len : Int) by omega)
  apply Classical.byContradiction
  intro h
  have fail : r.cost*(p.len : Int)<p.cost*(r.len : Int) := by omega
  have less := Int.mul_lt_mul_of_pos_right fail (show 0<(q.len : Int) by omega)
  grind

theorem Dom.add {r p q : Point} (u : Dom r p) (v : Dom r q) : Dom r (p+q) := by
  unfold Dom at *
  simp only [Point.cost_add,Point.len_add,Int.natCast_add]
  grind

private theorem Dom.zero_len {r q p : Point} (pos : 0<r.len) (zero : p.len=0) (h : Dom r p) : Dom q p := by
  simp only [Dom,zero,Int.natCast_zero,Int.mul_zero] at h ⊢
  have np : p.cost≤0 := by
    apply Classical.byContradiction
    intro wrong
    have gt := Int.mul_pos (show 0<p.cost by omega) (show 0<(r.len : Int) by omega)
    omega
  exact Int.mul_nonpos_of_nonpos_of_nonneg np (by omega)

def Loop (table : List (Production A)) (root : A) (p : Point) : Prop :=
  ∃ pre loop s,Valid (rules table) (fill pre (fill loop s)) ∧ tag (fill pre (fill loop s))=.name root ∧
    tag (fill loop s)=tag s ∧ growth loop=p

private def excess (r p : Point) := p.cost*(r.len : Int)-r.cost*(p.len : Int)

private theorem excess_add (r p q : Point) : excess r (p+q)=excess r p+excess r q := by
  simp [excess]; grind

private theorem excess_mul (r p : Point) (k : Nat) : excess r (p.mul k)=excess r p*(k : Int) := by
  simp [excess,Point.mul]; grind

theorem loop_upper {table : List (Production A)} {root : A} {r : Point}
    (upper : Upper (Generates table root) r) {p : Point} (h : Loop table root p) : Dom r p := by
  obtain ⟨pre,loop,s,valid,rt,same,rfl⟩ := h
  have bounded (k : Nat) : excess r (growth pre)+excess r (value s)+excess r (growth loop)*(k : Int)≤0 := by
    let t := fill pre (iterate loop s k)
    have tvalid := replace pre (same.trans (iter_tag loop same k).symm) valid (iter_valid loop same (inside pre valid) k)
    have rootTag : tag t=.name root := (replace_tag ((iter_tag loop same k).trans same.symm) pre).trans rt
    have cmp := upper (value t) ⟨t,tvalid,rootTag,rfl⟩
    have ht : excess r (value t)≤0 := by unfold excess; unfold Dom at cmp; omega
    simp only [t,value_fill,value_iterate,excess_add,excess_mul] at ht
    omega
  let a := excess r (growth pre)+excess r (value s)
  let b := excess r (growth loop)
  apply Classical.byContradiction
  intro wrong
  have pos : 1≤b := by dsimp [b,excess]; unfold Dom at wrong; omega
  let k := a.natAbs+1
  have small := bounded k
  change a+b*(k : Int)≤0 at small
  have amp := Int.mul_le_mul_of_nonneg_right pos (show 0≤(k : Int) by omega)
  have size := Int.le_natAbs (a := -a)
  rw [Int.natAbs_neg] at size
  simp only [Int.one_mul] at amp
  have big : -a<(k : Int) := by dsimp [k]; omega
  omega

def grid (n : Nat) : List Point := (List.range (n+1)).flatMap
  (fun l => (List.range (2*n+1)).map (fun (i : Nat) => ⟨l,(i : Int)-(n : Int)⟩))

theorem in_grid {p : Point} (h : p.norm≤n) : p∈grid n := by
  have upper := Int.le_natAbs (a := p.cost)
  have lower := Int.le_natAbs (a := -p.cost)
  rw [Int.natAbs_neg] at lower
  unfold Point.norm at h
  let i := (p.cost+(n:Int)).toNat
  have m : (i:Int)=p.cost+(n:Int) := by dsimp [i]; omega
  apply List.mem_flatMap.mpr
  exact ⟨p.len,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),Point.ext rfl (by simp [m])⟩⟩

def Candidate (table : List (Production A)) (root : A) (p : Point) : Prop :=
  0<p.len ∧ (Generates table root p ∨ Loop table root p)

noncomputable def choices (table : List (Production A)) (root : A) : List Point := open Classical in
  (grid (cutoff table root)).filter (fun p => decide (Candidate table root p))

theorem choice_mem {table : List (Production A)} {root : A} {p : Point} :
    p∈choices table root ↔ p∈grid (cutoff table root) ∧ Candidate table root p := by simp [choices]

def flat : Point := ⟨1,0⟩

def maxSlope : List Point→Point
  | [] => flat
  | p::ps => let q := maxSlope ps; if p.cost*(q.len : Int)≤q.cost*(p.len : Int) then q else p

theorem max_props (l : List Point) (positive : ∀q∈l,0<q.len) :
    0<(maxSlope l).len ∧ (∀q∈l,Dom (maxSlope l) q) ∧ Dom (maxSlope l) flat ∧
    (∀r,Dom r flat→(∀q∈l,Dom r q)→Dom r (maxSlope l)) := by
  induction l with
  | nil => exact ⟨by decide,by simp,Dom.refl _,fun _ h _ => h⟩
  | cons p ps ih =>
    obtain ⟨pos,above,base,optimal⟩ := ih (fun q h => positive q (by simp [h]))
    have posp := positive p (by simp)
    by_cases h : Dom (maxSlope ps) p
    · have e : maxSlope (p::ps)=maxSlope ps := by simp only [maxSlope]; exact ite_eq_left h
      rw [e]
      exact ⟨pos,fun q m => (List.mem_cons.mp m).elim (fun eq => eq ▸ h) (above q),base,
        fun r zero bound => optimal r zero (fun q hm => bound q (by simp [hm]))⟩
    · have e : maxSlope (p::ps)=p := by simp only [maxSlope]; exact ite_eq_right h
      rw [e]
      have better : Dom p (maxSlope ps) := by unfold Dom at *; omega
      exact ⟨posp,fun q m => (List.mem_cons.mp m).elim (fun eq => eq ▸ Dom.refl _) (fun hm => better.trans (above q hm) pos),
        better.trans base pos,fun r _ bound => bound p (by simp)⟩

theorem upper_of_choices {table : List (Production A)} {root : A} {ref q : Point}
    (bounded : Upper (Generates table root) ref) (positive : 0<ref.len)
    (choicesUpper : ∀p∈choices table root,Dom q p) : Upper (Generates table root) q := by
  have small (p : Point) (size : p.norm≤cutoff table root) (source : Generates table root p ∨ Loop table root p) : Dom q p := by
    by_cases z : p.len=0
    · exact Dom.zero_len positive z (source.elim (bounded p) (loop_upper bounded))
    · exact choicesUpper p (choice_mem.mpr ⟨in_grid size,by omega,source⟩)
  suffices claim : ∀ n,∀t : Tree (Label A),nodes t=n→Valid (rules table) t→tag t=.name root→Dom q (value t) by
    rintro p ⟨t,valid,tagged,rfl⟩
    exact claim _ t rfl valid tagged
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t count ok rt
    by_cases short : height t≤(alphabet table root).length
    · have h := Nat.le_trans (value_bound t) (magnitude_bound t ok)
      have cap := Nat.mul_le_mul_left (bound table) (Nat.pow_le_pow_right (by decide : 0<2)
        (show height t≤(alphabet table root).length+1 by omega))
      exact small _ (Nat.le_trans h cap) (.inl ⟨t,ok,rt,rfl⟩)
    · obtain ⟨pre,loop,s,form,nonempty,same,lim⟩ := small_pump ok rt (by omega)
      subst t
      let cut := fill pre s
      have valid := replace pre same ok (inside loop (inside pre ok))
      have tagged := (replace_tag same pre).symm.trans rt
      have decreased : nodes cut<n := by
        have cor := nodes_positive nonempty
        simp only [nodes,measure_fill] at count
        simp only [cut,nodes,measure_fill]; omega
      have ds := ih _ decreased cut rfl valid tagged
      have dg := small _ lim (.inr ⟨pre,loop,s,ok,rt,same,rfl⟩)
      have e : value (fill pre (fill loop s))=growth loop+value cut := by
        simp only [cut,value_fill]; ext <;> simp <;> omega
      rw [e]; exact dg.add ds

/-- Any finite weighted CFG with a bounded slope and a positive-length,
zero-cost output has a rational supremum of its output slopes. -/
theorem finite_rational_sup (table : List (Production A)) (root : A)
    (bounded : ∃r,0<r.len ∧ Upper (Generates table root) r)
    (zero : ∃p,Generates table root p ∧ 0<p.len ∧ p.cost=0) : RationalSup (Generates table root) := by
  obtain ⟨ref,rp,rb⟩ := bounded
  obtain ⟨z,gz,zp,za⟩ := zero
  obtain ⟨pos,upper,_,best⟩ := max_props (choices table root) (fun _ h => (choice_mem.mp h).2.1)
  refine ⟨_,pos,upper_of_choices rb rp upper,?_⟩
  intro r _ h
  have limit := h z gz
  have nonneg : 0≤r.cost := by
    simp [Dom,za] at limit
    apply Classical.byContradiction
    intro bad
    have neg := Int.mul_neg_of_neg_of_pos (show r.cost<0 by omega) (show 0<(z.len:Int) by omega)
    omega
  apply best r (by simpa [flat,Dom] using nonneg)
  intro p member
  exact (choice_mem.mp member).2.2.elim (h p) (loop_upper h)

end WellNestedWordProblem.SurfaceMCFG.Binary
