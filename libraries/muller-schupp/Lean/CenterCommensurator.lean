import CenterSlope
import CheckedPathLanguages

/-! The algebraic descent from finite index for a central infinite cyclic
subgroup to local virtual cyclicity of the whole cyclic commensurator. -/
namespace MullerSchupp.CenterCommensurator

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages MullerSchupp.CyclicWeightCoordinates
open MullerSchupp.CenterGeometry (zpow_inv)
variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

def subgroupOn (xs : List G) : Subgroup G :=
  ⟨Generated xs,.one,fun x y => .mul x y,fun x => .inv x⟩

theorem subgroup_pow (s : Subgroup G) {x : G} (hx : s.mem x) (n : Nat) : s.mem (pow x n) := by
  induction n with
  | zero => exact s.one
  | succ n ih => exact s.mul ih hx

def Covered (z : G) (reps : List G) (H : G → Prop) :=
  ∀ x, H x → ∃ r ∈ reps, ∃ i : Int, x = zpow z i ⋆ r

private theorem minimum_pos {P : Nat → Prop} (n : Nat) (hpos : 0<n) (hn : P n) :
    ∃ m, 0<m ∧ P m ∧ ∀ j, 0<j → P j → m≤j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ m, m<n ∧ 0<m ∧ P m
    · obtain ⟨m,lt,pos,hm⟩ := small; exact ih m lt pos hm
    · exact ⟨n,hpos,hn,fun j pos hj => Nat.le_of_not_gt (fun lt => small ⟨j,lt,pos,hj⟩)⟩

/-- The intersection of a subgroup with a cyclic group is cyclic, even when
the generator of the ambient cyclic group is not in the subgroup. -/
theorem cyclic_intersection (h : Subgroup G) (z : G) :
    ∃ y, h.mem y ∧ ∀ n : Int, h.mem (zpow z n) → ∃ k : Int, zpow z n = zpow y k := by
  classical
  suffices nat : ∃ y, h.mem y ∧ ∀ n : Nat, h.mem (pow z n) → ∃ k : Nat, pow z n = pow y k by
    obtain ⟨y,hy,all⟩ := nat
    refine ⟨y,hy,?_⟩
    intro n hn
    cases n with
    | ofNat n => obtain ⟨k,eq⟩ := all n hn; exact ⟨k,eq⟩
    | negSucc n =>
      have eq : zpow z (.negSucc n) = ι (pow z (n+1)) := pow_inv z _
      rw [eq] at hn ⊢
      have pos : h.mem (pow z (n+1)) := by simpa using h.inv hn
      obtain ⟨k,same⟩ := all _ pos
      exact ⟨-(k:Int),by rw [zpow_neg_nat,same]⟩
  by_cases has : ∃ n, 0<n ∧ h.mem (pow z n)
  · obtain ⟨n,hn,hmem⟩ := has
    obtain ⟨m,hm,hy,least⟩ := minimum_pos (P := fun b => h.mem (pow z b)) n hn hmem
    refine ⟨pow z m,hy,?_⟩
    intro n hn
    let k := n/m
    let r := n%m
    have split : m*k+r=n := Nat.div_add_mod _ _
    have multiple := subgroup_pow h hy k
    rw [pow_mul] at multiple
    have hr : h.mem (pow z r) := by
      have all := h.mul (h.inv multiple) hn
      rw [← split,pow_add] at all
      simpa using all
    have zero : r=0 := by
      by_cases eq : r=0
      · exact eq
      · have lower := least r (by omega) hr
        have upper : r<m := Nat.mod_lt n hm
        omega
    exact ⟨k,by rw [pow_mul,← split,zero,Nat.add_zero]⟩
  · refine ⟨𝟙,h.one,?_⟩
    intro n hn
    cases n with
    | zero => exact ⟨0,rfl⟩
    | succ n => exact False.elim (has ⟨n+1,by omega,hn⟩)

/-- Intersect a finite ambient coset cover with any subgroup and adjust the
cyclic generator and representatives to lie in that subgroup. -/
theorem vc_of_covered (h : Subgroup G) {z : G} {reps : List G} (cover : Covered z reps h.mem) :
    VirtuallyCyclic h.mem := by
  classical
  obtain ⟨y,hy,line⟩ := cyclic_intersection h z
  let existsAt (r : G) := ∃ a, h.mem a ∧ ∃ i : Int, a=zpow z i ⋆ r
  let rep (r : G) := if e : existsAt r then Classical.choose e else 𝟙
  have spec (r : G) (e : existsAt r) : h.mem (rep r) ∧ ∃ i : Int, rep r=zpow z i ⋆ r := by
    simpa [rep,e] using Classical.choose_spec e
  refine ⟨y,hy,reps.map rep,?_,?_⟩
  · intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    by_cases e : existsAt r
    · exact (spec r e).1
    · simpa [rep,e] using h.one
  · intro x hx
    obtain ⟨r,hr,i,hi⟩ := cover x hx
    have e : existsAt r := ⟨x,hx,i,hi⟩
    obtain ⟨hrep,j,hj⟩ := spec r e
    have diff : x ⋆ ι (rep r) = zpow z (i + -j) := by
      rw [hi,hj,zpow_add]
      simp [GroupLaw.assoc,zpow_inv]
    have ld := h.mul hx (h.inv hrep)
    rw [diff] at ld
    obtain ⟨k,hk⟩ := line _ ld
    have back : x = zpow y k ⋆ rep r := by rw [← hk,← diff,GroupLaw.assoc]; simp
    refine ⟨rep r,List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
    cases k with
    | ofNat n => exact ⟨n,Or.inl back⟩
    | negSucc n => exact ⟨n+1,Or.inr (by simpa only [zpow,pow_inv] using back)⟩

def Signed (z g : G) := UpToInv (conj g z) z

theorem signed_mul {z a b : G} (ha : Signed z a) (hb : Signed z b) : Signed z (a ⋆ b) := by
  change UpToInv (conj (a ⋆ b) z) z
  rw [conj_comp]
  rcases hb with hb | hb
  · rw [hb]; exact ha
  · rw [hb,conj_inv]
    rcases ha with ha | ha
    · exact Or.inr (by rw [ha])
    · exact Or.inl (by simp [ha])

theorem inverse_sign {z a : G} (h : Signed z a) : conj (ι a) z = conj a z := by
  have strip : conj (ι a) (conj a z) = z := by rw [← conj_comp,GroupLaw.inv_mul,one_conj]
  rcases h with h | h
  · rwa [h] at strip ⊢
  · rw [h,conj_inv] at strip
    simpa [h] using congrArg GroupLaw.inv strip

theorem signed_inv {z a : G} (h : Signed z a) : Signed z (ι a) := by
  simpa only [Signed,inverse_sign h] using h

theorem sign_of_power {z a : G} (h : Signed z a) (k : Nat) : Signed (pow z k) a := by
  change UpToInv (conj a (pow z k)) (pow z k)
  rw [conj_pow]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h,pow_inv])

theorem common_power (z : G) (xs : List G)
    (oneAt : ∀ a ∈ xs, ∃ m, 0<m ∧ Signed (pow z m) a) :
    ∃ M, 0<M ∧ ∀ a ∈ xs, Signed (pow z M) a := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons b ys ih =>
    obtain ⟨k,hk,sb⟩ := oneAt b (by simp)
    obtain ⟨j,hj,rest⟩ := ih (fun a ha => oneAt a (by simp [ha]))
    refine ⟨k*j,Nat.mul_pos hk hj,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · simpa only [pow_mul] using sign_of_power sb j
    · simpa only [pow_mul,Nat.mul_comm j k] using sign_of_power (rest a tail) k

theorem sign_reps (z : G) : ∃ rs : List G, 𝟙 ∈ rs ∧ (∀ r ∈ rs, Signed z r) ∧
    ∀ a, Signed z a → ∃ r ∈ rs, conj a z = conj r z := by
  classical
  by_cases rev : ∃ a, conj a z=ι z
  · obtain ⟨b,hb⟩ := rev
    refine ⟨[𝟙,b],by simp,?_,?_⟩
    · intro r hr; rcases List.mem_cons.mp hr with rfl | tail
      · exact Or.inl (one_conj z)
      · obtain rfl := List.mem_singleton.mp tail; exact Or.inr hb
    · intro a h; rcases h with h | h
      · exact ⟨𝟙,by simp,by rw [h,one_conj]⟩
      · exact ⟨b,by simp,h.trans hb.symm⟩
  · refine ⟨[𝟙],by simp,?_,?_⟩
    · intro r hr; obtain rfl := List.mem_singleton.mp hr; exact Or.inl (one_conj z)
    · intro a h; rcases h with h | h
      · exact ⟨𝟙,by simp,by rw [h,one_conj]⟩
      · exact False.elim (rev ⟨a,h⟩)

theorem correction {z a b : G} (hb : Signed z b) (same : conj a z = conj b z) :
    conj (a ⋆ ι b) z = z := by
  rw [conj_comp,inverse_sign hb]
  rcases hb with pos | neg
  · rw [pos,same,pos]
  · rw [neg,conj_inv,same,neg]; simp

/-- The central grid theorem, in the marked form needed for finitely
generated subgroups of a larger ambient group. -/
def CentralFiniteIndex (G : Type) [GroupLaw G] :=
  ∀ (xs : List G) (z : G), Generated xs z → InfiniteOrder z →
    (∀ a ∈ xs, conj a z = z) → ∃ rs, Covered z rs (Generated xs)

/-- A finite list of generators acting on an infinite cyclic subgroup by
sign has a finite-index cyclic subgroup after the central theorem is applied
to its finitely generated orientation kernel enlarged by the cyclic axis. -/
theorem vc_of_signed (central : CentralFiniteIndex G) (xs : List G) {z : G}
    (inf : InfiniteOrder z) (norm : ∀ a ∈ xs, Signed z a) : VirtuallyCyclic (Generated xs) := by
  classical
  obtain ⟨rs,unit,sign,rep⟩ := sign_reps z
  let sym := xs ++ xs.map GroupLaw.inv
  have normal (a : G) (ha : a ∈ sym) : Signed z a := by
    rcases List.mem_append.mp ha with h | h
    · exact norm a h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h; exact signed_inv (norm b hb)
  let all := rs.flatMap fun r => sym.flatMap fun a => rs.map fun t => r ⋆ a ⋆ ι t
  let ks := z :: all.filter (fun c => decide (conj c z=z))
  have turns (c : G) (hc : c ∈ ks) : conj c z=z := by
    rcases List.mem_cons.mp hc with rfl | tail
    · exact conj_self _
    · simpa using (List.mem_filter.mp tail).2
  have step (r : G) (hr : r ∈ rs) (a : G) (ha : a ∈ sym) :
      ∃ c, Generated ks c ∧ ∃ t ∈ rs, r ⋆ a = c ⋆ t := by
    obtain ⟨t,ht,same⟩ := rep _ (signed_mul (sign r hr) (normal a ha))
    let c := r ⋆ a ⋆ ι t
    have correct : conj c z=z := correction (sign t ht) same
    have listed : c ∈ all := List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩
    have gen : c ∈ ks := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨listed,by simpa using correct⟩)
    exact ⟨c,.letter gen,t,ht,by simp [c,GroupLaw.assoc]⟩
  let normalForm (a : G) := ∀ r ∈ rs, ∃ c, Generated ks c ∧ ∃ t ∈ rs, r ⋆ a = c ⋆ t
  have first : normalForm 𝟙 := fun r hr => ⟨𝟙,.one,r,hr,by simp⟩
  have product {a b : G} (ha : normalForm a) (hb : normalForm b) : normalForm (a ⋆ b) := by
    intro r hr
    obtain ⟨c,hc,t,ht,e⟩ := ha r hr
    obtain ⟨d,hd,u,hu,f⟩ := hb t ht
    exact ⟨c ⋆ d,.mul hc hd,u,hu,by rw [← GroupLaw.assoc,e,GroupLaw.assoc,f,GroupLaw.assoc]⟩
  have word {a : G} (ha : Generated xs a) : normalForm a ∧ normalForm (ι a) := by
    induction ha with
    | one =>
      exact ⟨first,by simpa [show ι (𝟙 : G)=𝟙 from (PathGrowth.inv_unique (GroupLaw.one_mul (𝟙 : G))).symm] using first⟩
    | @letter a ha =>
      exact ⟨fun r hr => step r hr a (List.mem_append_left _ ha),
        fun r hr => step r hr (ι a) (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩
    | mul _ _ ih jk => exact ⟨product ih.1 jk.1,by simpa using product jk.2 ih.2⟩
    | inv _ ih => exact ⟨ih.2,by simpa using ih.1⟩
  obtain ⟨cs,cover⟩ := central ks z (.letter (by simp [ks])) inf turns
  apply vc_of_covered (subgroupOn xs) (z := z) (reps := cs.flatMap fun c => rs.map fun r => c ⋆ r)
  intro a ha
  obtain ⟨c,hc,t,ht,normal⟩ := (word ha).1 𝟙 unit
  obtain ⟨d,hd,i,form⟩ := cover c hc
  exact ⟨d ⋆ t,List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,i,by simpa [form,GroupLaw.assoc] using normal⟩

theorem local_vc (central : CentralFiniteIndex G) (w : MullerSchupp.PathGrowth.WordLength G) (z : G)
    (inf : InfiniteOrder z) {C I : Nat} (linear : ∀ n, n ≤ I+C*w.len (pow z n)) :
    LocallyVC (commensurator z) := by
  intro xs all
  have sign (a : G) (ha : a ∈ xs) : ∃ m, 0<m ∧ Signed (pow z m) a := by
    obtain ⟨m,n,hm,_,eq⟩ := all a ha
    have same := MullerSchupp.CenterGeometry.conjugate_exponents w z linear eq
    subst n
    refine ⟨m,hm,?_⟩
    change UpToInv (conj a (pow z m)) (pow z m)
    rw [conj_pow]
    rcases eq with eq | eq
    · exact Or.inl eq.symm
    · exact Or.inr (by simpa using (congrArg GroupLaw.inv eq).symm)
  obtain ⟨M,hM,signed⟩ := common_power z xs sign
  have big : InfiniteOrder (pow z M) := by
    intro n hn eq; rw [pow_mul] at eq; exact inf _ (Nat.mul_pos hM hn) eq
  exact vc_of_signed central xs big signed

end MullerSchupp.CenterCommensurator
