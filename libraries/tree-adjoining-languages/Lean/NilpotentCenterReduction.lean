import CenterQuotient

/-! A finite-index subgroup and nilpotence are both expressed by elementary
group data. A nilpotent tower successively quotients by central kernels. -/
namespace TreeAdjoiningLanguages.NilpotentCenterReduction
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages MullerSchupp.CyclicWeightCoordinates MullerSchupp.CenterCommensurator
open MullerSchupp.CenterGeometry (Hom zpow_central zpow_inv)
variable {G Q : Type} [GroupLaw G] [GroupLaw Q]
local notation "𝟙" => GroupLaw.one
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
attribute [local simp] MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

def FiniteSet (P : G → Prop) := ∃ xs : List G, ∀ x, P x → x ∈ xs
def Central (z : G) := ∀ g : G, z ⋆ g = g ⋆ z

def Index (K H : Subgroup G) : Prop :=
  (∀ x, K.mem x → H.mem x) ∧ ∃ rs : List G, (∀ r ∈ rs, H.mem r) ∧
    ∀ x, H.mem x → ∃ r ∈ rs, K.mem (x ⋆ ι r)

def All (G : Type) [GroupLaw G] : Subgroup G := ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ => trivial⟩

theorem span_iff {xs : List G} {x : G} : MullerSchupp.PathGrowth.Span xs x ↔ Generated xs x := by
  constructor
  · intro h; induction h with
    | unit => exact .one
    | gen h => exact .letter h
    | mult _ _ a b => exact .mul a b
    | inv _ a => exact .inv a
  · intro h; induction h with
    | one => exact .unit
    | letter h => exact .gen h
    | mul _ _ a b => exact .mult a b
    | inv _ a => exact .inv a

theorem generated_inside (H : Subgroup G) {xs : List G} (h : ∀ x ∈ xs, H.mem x) :
    ∀ {x}, Generated xs x → H.mem x := by
  intro x hx; induction hx with
  | one => exact H.one
  | letter ha => exact h _ ha
  | mul _ _ a b => exact H.mul a b
  | inv _ a => exact H.inv a

/-- Right Schreier rewriting with redundant representatives allowed. -/
theorem finite_index_generators {K H : Subgroup G} (index : Index K H)
    (fg : MullerSchupp.PathGrowth.FinitelyGenerated H.mem) : MullerSchupp.PathGrowth.FinitelyGenerated K.mem := by
  classical
  obtain ⟨incl,rs,inside,coset⟩ := index
  obtain ⟨xs,generates⟩ := fg
  let reps := 𝟙 :: rs
  let alphabet := xs ++ xs.map GroupLaw.inv
  have repsMem (r : G) (hr : r ∈ reps) : H.mem r := by
    rcases List.mem_cons.mp hr with rfl | later
    · exact H.one
    · exact inside _ later
  have lettersMem (a : G) (ha : a ∈ alphabet) : H.mem a := by
    rcases List.mem_append.mp ha with mem | mem
    · exact (generates a).mpr (.gen mem)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      exact H.inv ((generates b).mpr (.gen hb))
  let corrections := reps.flatMap fun r => alphabet.flatMap fun a => reps.map fun t => r ⋆ a ⋆ ι t
  let ks := (reps ++ corrections).filter (fun a => decide (K.mem a))
  have inK (a : G) (ha : a ∈ ks) : K.mem a := of_decide_eq_true (List.mem_filter.mp ha).2
  let form := fun a : G => ∀ r ∈ reps, ∃ d, Generated ks d ∧ ∃ t ∈ reps, r ⋆ a = d ⋆ t
  have step (a : G) (ha : a ∈ alphabet) : form a := by
    intro r hr
    obtain ⟨t,ht,ok⟩ := coset _ (H.mul (repsMem r hr) (lettersMem a ha))
    have ht' : t ∈ reps := List.mem_cons_of_mem _ ht
    have actual : r ⋆ a ⋆ ι t ∈ corrections :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ht',rfl⟩⟩⟩
    exact ⟨_,.letter (List.mem_filter.mpr ⟨List.mem_append_right _ actual,decide_eq_true ok⟩),
      t,ht',by simp [GroupLaw.assoc]⟩
  have first : form 𝟙 := fun r hr => ⟨𝟙,.one,r,hr,by simp⟩
  have mult {a b : G} (u : form a) (v : form b) : form (a ⋆ b) := by
    intro r hr
    obtain ⟨d,hd,t,ht,e⟩ := u r hr; obtain ⟨f,hf,z,hz,j⟩ := v t ht
    exact ⟨d ⋆ f,.mul hd hf,z,hz,by rw [← GroupLaw.assoc,e,GroupLaw.assoc,j,GroupLaw.assoc]⟩
  have word {a : G} (ha : Generated xs a) : form a ∧ form (ι a) := by
    induction ha with
    | one => exact ⟨first,by simpa [show ι (𝟙 : G) = 𝟙 from (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul _)).symm] using first⟩
    | @letter a ha => exact ⟨step a (List.mem_append_left _ ha),
        step _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩
    | mul _ _ a b => exact ⟨mult a.1 b.1,by simpa using mult b.2 a.2⟩
    | inv _ a => exact ⟨a.2,by simpa using a.1⟩
  refine ⟨ks,fun a => ⟨?_,fun ha => generated_inside K inK (span_iff.mp ha)⟩⟩
  intro ha
  obtain ⟨d,hd,t,ht,e⟩ := (word (span_iff.mp ((generates a).mp (incl _ ha)))).1 𝟙 (by simp [reps])
  rw [GroupLaw.one_mul] at e
  have tK := K.mul (K.inv (generated_inside K inK hd)) ha
  rw [e,MullerSchupp.PathGrowth.inv_left] at tK
  exact span_iff.mpr (e ▸ Generated.mul hd (.letter (List.mem_filter.mpr ⟨List.mem_append_left _ ht,decide_eq_true tK⟩)))

private theorem finite_cosets {K H : Subgroup G} (ind : Index K H) (finite : FiniteSet K.mem) :
    FiniteSet H.mem := by
  obtain ⟨_,rs,_,cover⟩ := ind
  obtain ⟨ks,members⟩ := finite
  refine ⟨ks.flatMap fun a => rs.map (a ⋆ ·),?_⟩
  intro x hx; obtain ⟨r,hr,correct⟩ := cover x hx
  exact List.mem_flatMap.mpr ⟨x ⋆ ι r,members _ correct,List.mem_map.mpr ⟨r,hr,by simp [GroupLaw.assoc]⟩⟩

private theorem finite_powers (z : G) (n : Nat) (hn : 0<n) (torsion : pow z n = 𝟙) :
    FiniteSet (fun a => ∃ i : Int, a = zpow z i) := by
  let ps := (List.range n).map (pow z)
  have mem (j : Nat) : pow z j ∈ ps :=
    List.mem_map.mpr ⟨j%n,List.mem_range.mpr (Nat.mod_lt _ hn),(pow_mod torsion _).symm⟩
  refine ⟨ps ++ ps.map GroupLaw.inv,?_⟩
  rintro _ ⟨i,rfl⟩
  cases i with
  | ofNat j => exact List.mem_append_left _ (mem j)
  | negSucc j =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨pow z (j+1),mem _,(pow_inv z _).symm⟩)

/-- Collect the powers of each central generator.  Finite-order generators
give an explicit finite cover, without using the abelian structure theorem. -/
theorem finite_central_torsion (xs : List G) (central : ∀ x ∈ xs, Central x)
    (torsion : ∀ x ∈ xs, ¬ InfiniteOrder x) : FiniteSet (Generated xs) := by
  classical
  induction xs with
  | nil =>
    refine ⟨[𝟙],?_⟩
    intro a ha
    have inside := generated_inside (⟨fun x : G => x=𝟙,rfl,by rintro _ _ rfl rfl; simp,
      by rintro _ rfl; exact (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul _)).symm⟩ : Subgroup G)
      (xs := []) (by simp) ha
    simpa using inside
  | cons z xs ih =>
    have center := central z (by simp)
    have noInf := torsion z (by simp)
    have period : ∃ n, 0<n ∧ pow z n=𝟙 := by simpa [InfiniteOrder] using noInf
    obtain ⟨n,hn,per⟩ := period
    obtain ⟨ps,powerMem⟩ := finite_powers z n hn per
    obtain ⟨ts,tailMem⟩ := ih (fun a h => central a (by simp [h])) (fun a h => torsion a (by simp [h]))
    let forms : Subgroup G := {
      mem a := ∃ i : Int, ∃ u, Generated xs u ∧ a = zpow z i ⋆ u
      one := ⟨0,𝟙,.one,by simp [zpow,pow]⟩
      mul := by
        rintro a b ⟨i,u,hu,rfl⟩ ⟨j,v,hv,rfl⟩
        refine ⟨i+j,u ⋆ v,.mul hu hv,?_⟩
        rw [zpow_add,GroupLaw.assoc,← GroupLaw.assoc u,← zpow_central center j u]
        simp [GroupLaw.assoc]
      inv := by
        rintro a ⟨i,u,hu,rfl⟩
        exact ⟨-i,ι u,.inv hu,by rw [MullerSchupp.PathGrowth.inv_product,zpow_inv,zpow_central center]⟩
    }
    have inForm (a : G) (ha : a ∈ z::xs) : forms.mem a := by
      rcases List.mem_cons.mp ha with rfl | tail
      · exact ⟨1,𝟙,.one,by simp [zpow,pow]⟩
      · exact ⟨0,a,.letter tail,by simp [zpow,pow]⟩
    refine ⟨ps.flatMap fun p => ts.map (p ⋆ ·),?_⟩
    intro a ha; obtain ⟨i,u,hu,rfl⟩ := generated_inside forms inForm ha
    exact List.mem_flatMap.mpr ⟨zpow z i,powerMem _ ⟨i,rfl⟩,List.mem_map.mpr ⟨u,tailMem _ hu,rfl⟩⟩

/-- A terminating sequence of epimorphisms with central kernels.  Taking the
quotients along any central series is the usual central-extension definition of
nilpotence. Neither finite generation nor any condition on the center's
cardinality is part of the definition. -/
inductive Nilpotent : (A : Type) → [GroupLaw A] → Prop where
  | trivial {A : Type} [GroupLaw A] (unit : ∀ a : A, a=𝟙) : Nilpotent A
  | extend {A B : Type} [GroupLaw A] [GroupLaw B] (π : Hom A B)
      (onto : ∀ b, ∃ a, π.map a=b) (centralKernel : ∀ a, π.map a=𝟙 → Central a)
      (next : Nilpotent B) : Nilpotent A

private def kernel (π : Hom G Q) : Subgroup G where
  mem a := π.map a=𝟙
  one := π.unit
  mul := by intro a b ha hb; rw [π.mult,ha,hb]; simp
  inv := by intro a ha; rw [π.inverse,ha]; exact (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul _)).symm

private theorem kernel_index (π : Hom G Q) (onto : ∀ q, ∃ a, π.map a=q)
    (finite : FiniteSet (All Q).mem) : Index (kernel π) (All G) := by
  classical
  obtain ⟨qs,mem⟩ := finite
  let r := fun q => (onto q).choose
  refine ⟨fun _ _ => trivial,qs.map r,fun _ _ => trivial,?_⟩
  intro a _
  refine ⟨r (π.map a),List.mem_map.mpr ⟨π.map a,mem _ trivial,rfl⟩,?_⟩
  change π.map (a ⋆ ι (r (π.map a)))=𝟙
  rw [π.mult,π.inverse,(onto _).choose_spec,GroupLaw.mul_inv]

private theorem image_fg (π : Hom G Q) (onto : ∀ b, ∃ a, π.map a=b)
    (fg : MullerSchupp.PathGrowth.FinitelyGenerated (All G).mem) : MullerSchupp.PathGrowth.FinitelyGenerated (All Q).mem := by
  obtain ⟨xs,hx⟩ := fg
  refine ⟨xs.map π.map,fun q => ⟨fun _ => ?_,fun _ => trivial⟩⟩
  obtain ⟨a,rfl⟩ := onto q
  have image {a : G} (h : Generated xs a) : Generated (xs.map π.map) (π.map a) := by
    induction h with
    | one => rw [π.unit]; exact .one
    | letter mem => exact .letter (List.mem_map.mpr ⟨_,mem,rfl⟩)
    | mul _ _ l r => rw [π.mult]; exact .mul l r
    | inv _ l => rw [π.inverse]; exact .inv l
  exact span_iff.mpr (image (span_iff.mp ((hx _).mp trivial)))

private theorem central_of_fix {xs : List G} (gen : ∀ a, Generated xs a) {z : G}
    (fixes : ∀ a ∈ xs, conj a z=z) : Central z := by
  let fixer : Subgroup G := {
    mem a := conj a z=z
    one := one_conj z
    mul := by intro a b ha hb; rw [conj_comp,hb,ha]
    inv := by
      intro a ha
      calc conj (ι a) z = conj (ι a) (conj a z) := by rw [ha]
           _ = z := by rw [← conj_comp,GroupLaw.inv_mul,one_conj]
  }
  intro a
  have eq : conj a z=z := generated_inside fixer fixes (gen a)
  have h := congrArg (· ⋆ a) eq
  simpa [conj,GroupLaw.assoc] using h.symm

private theorem common_exponent (xs : List G) (z : G)
    (somePower : ∀ a ∈ xs, ∃ n, 0<n ∧ conj a (pow z n)=pow z n) :
    ∃ n, 0<n ∧ ∀ a ∈ xs, conj a (pow z n)=pow z n := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a xs ih =>
    obtain ⟨m,hm,h₁⟩ := somePower a (by simp)
    obtain ⟨n,hn,h₂⟩ := ih fun x h => somePower x (by simp [h])
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · rw [← pow_mul,conj_pow,h₁]
    · rw [Nat.mul_comm,← pow_mul,conj_pow,h₂ _ h]

private theorem pow_product (a z : G) (center : Central a) (n : Nat) :
    pow (a ⋆ z) n = pow a n ⋆ pow z n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    simp only [pow,ih,GroupLaw.assoc]
    rw [← GroupLaw.assoc (pow z n),← center (pow z n),GroupLaw.assoc]

private theorem lift_central (π : Hom G Q) {z : G} (center : Central (π.map z))
    (kernelCentral : ∀ c, π.map c=𝟙 → Central c)
    (torsion : ∀ c, π.map c=𝟙 → ¬ InfiniteOrder c) (a : G) :
    ∃ n, 0<n ∧ conj a (pow z n)=pow z n := by
  classical
  let d := conj a z ⋆ ι z
  have inK : π.map d=𝟙 := by
    simp only [d,conj,π.mult,π.inverse,GroupLaw.assoc]
    rw [← GroupLaw.assoc (π.map a),← center (π.map a)]
    simp [GroupLaw.assoc]
  have per : ∃ n, 0<n ∧ pow d n=𝟙 := by simpa [InfiniteOrder] using torsion d inK
  obtain ⟨n,hn,t⟩ := per
  have write : conj a z=d ⋆ z := by simp [d,GroupLaw.assoc]
  exact ⟨n,hn,by rw [conj_pow,write,pow_product d z (kernelCentral d inK),t,GroupLaw.one_mul]⟩

/-- An infinite finitely generated nilpotent group has an infinite-order
central element. This induction includes finiteness of the central kernel
when the preceding quotient is finite and that kernel is torsion. -/
theorem center_or_finite (nilp : Nilpotent G) (fg : MullerSchupp.PathGrowth.FinitelyGenerated (All G).mem) :
    FiniteSet (All G).mem ∨ ∃ z : G, InfiniteOrder z ∧ Central z := by
  classical
  induction nilp with
  | trivial unit =>
    exact Or.inl ⟨[𝟙],fun a _ => by simp [unit a]⟩
  | @extend A B _ _ π onto kernelCentral next ih =>
    by_cases present : ∃ z : A, InfiniteOrder z ∧ Central z
    · exact Or.inr present
    have torsion (c : A) (inK : π.map c=𝟙) : ¬ InfiniteOrder c :=
      fun inf => present ⟨c,inf,kernelCentral _ inK⟩
    rcases ih (image_fg π onto fg) with finite | ⟨q,inf,central⟩
    · have index := kernel_index π onto finite
      obtain ⟨ks,gen⟩ := finite_index_generators index fg
      have letters (k : A) (hk : k ∈ ks) : π.map k=𝟙 := (gen k).mpr (.gen hk)
      obtain ⟨xs,members⟩ := finite_central_torsion ks
        (fun k hk => kernelCentral k (letters k hk)) (fun k hk => torsion k (letters k hk))
      exact Or.inl (finite_cosets index ⟨xs,fun a ha => members a (span_iff.mp ((gen a).mp ha))⟩)
    · obtain ⟨z,hz⟩ := onto q
      obtain ⟨xs,hxs⟩ := fg
      have cq : Central (π.map z) := hz ▸ central
      obtain ⟨n,hn,eq⟩ := common_exponent xs z fun a _ => lift_central π cq kernelCentral torsion a
      refine Or.inr ⟨pow z n,?_,central_of_fix (fun a => span_iff.mp ((hxs a).mp trivial)) eq⟩
      intro j hj unit
      have project := congrArg π.map unit
      rw [pow_mul,π.power,π.unit,hz] at project
      exact inf _ (Nat.mul_pos hn hj) project

def VirtuallyNilpotent (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, Index K H ∧ Nilpotent {g : G // K.mem g}

private theorem intrinsic_fg (K : Subgroup G) (fg : MullerSchupp.PathGrowth.FinitelyGenerated K.mem) :
    MullerSchupp.PathGrowth.FinitelyGenerated (All {g : G // K.mem g}).mem := by
  obtain ⟨xs,gen⟩ := fg
  have member (a : G) (ha : a ∈ xs) : K.mem a := (gen a).mpr (.gen ha)
  let ys : List {a // K.mem a} := xs.attach.map fun a => ⟨a.val,member a.val a.property⟩
  have lift {x : G} (hx : MullerSchupp.PathGrowth.Span xs x) (kx : K.mem x) :
      MullerSchupp.PathGrowth.Span ys (⟨x,kx⟩ : {a // K.mem a}) := by
    induction hx with
    | unit => exact .unit
    | @gen a ha =>
      exact .gen (List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,rfl⟩)
    | @mult a b ha hb ih jh => exact .mult (ih ((gen a).mpr ha)) (jh ((gen b).mpr hb))
    | inv ha ih => exact .inv (ih ((gen _).mpr ha))
  exact ⟨ys,fun a => ⟨fun _ => lift ((gen _).mp a.property) a.property,fun _ => trivial⟩⟩

/-- Find the finite-index finitely generated subgroup and its axis, with all
membership and conjugation assertions expressed in the original group. -/
theorem central_finite_index_subgroup (H : Subgroup G) (fg : MullerSchupp.PathGrowth.FinitelyGenerated H.mem)
    (big : InfiniteSet H.mem) (vn : VirtuallyNilpotent H) :
    ∃ K : Subgroup G, Index K H ∧ MullerSchupp.PathGrowth.FinitelyGenerated K.mem ∧
      ∃ z : G, K.mem z ∧ InfiniteOrder z ∧ ∀ a, K.mem a → conj a z=z := by
  obtain ⟨K,index,nilp⟩ := vn
  have fK := finite_index_generators index fg
  rcases center_or_finite nilp (intrinsic_fg K fK) with finite | ⟨z,inf,cent⟩
  · obtain ⟨ks,members⟩ := finite
    have finK : FiniteSet K.mem := ⟨ks.map Subtype.val,fun a ha =>
      List.mem_map.mpr ⟨⟨a,ha⟩,members _ trivial,rfl⟩⟩
    obtain ⟨ls,allMem⟩ := finite_cosets index finK
    obtain ⟨a,ha,absent⟩ := big ls
    exact False.elim (absent (allMem a ha))
  · refine ⟨K,index,fK,z.val,z.property,?_,?_⟩
    · intro n hn unit
      apply inf n hn
      apply Subtype.ext
      exact ((MullerSchupp.CenterQuotient.includeSubgroup K).power z n).trans unit
    · intro a ha
      have eq := congrArg Subtype.val (cent (⟨a,ha⟩ : {g // K.mem g}))
      change z.val ⋆ a = a ⋆ z.val at eq
      simp [conj,← eq,GroupLaw.assoc]

/-- Applying the central-axis grid conclusion (§4) to that finite-index
subgroup gives an actual cyclic coset cover of the original subgroup. -/
theorem vc_of_virtually_nilpotent (central : CentralFiniteIndex G) (H : Subgroup G)
    (fg : MullerSchupp.PathGrowth.FinitelyGenerated H.mem) (vn : VirtuallyNilpotent H) :
    VirtuallyCyclic H.mem := by
  classical
  by_cases big : InfiniteSet H.mem
  · obtain ⟨K,index,⟨xs,gen⟩,z,hz,inf,fixes⟩ := central_finite_index_subgroup H fg big vn
    obtain ⟨ds,small⟩ := central xs z (span_iff.mp ((gen z).mp hz)) inf
      (fun a ha => fixes a ((gen a).mpr (.gen ha)))
    obtain ⟨_,rs,_,cover⟩ := index
    apply vc_of_covered H (z := z) (reps := ds.flatMap fun d => rs.map (d ⋆ ·))
    intro a ha
    obtain ⟨r,hr,hk⟩ := cover a ha
    obtain ⟨d,hd,i,form⟩ := small _ (span_iff.mp ((gen _).mp hk))
    refine ⟨d ⋆ r,List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨r,hr,rfl⟩⟩,i,?_⟩
    calc a = a ⋆ ι r ⋆ r := by simp [GroupLaw.assoc]
         _ = zpow z i ⋆ (d ⋆ r) := by rw [form,GroupLaw.assoc]
  · obtain ⟨xs,allMem⟩ : FiniteSet H.mem := by simpa [InfiniteSet,FiniteSet] using big
    apply vc_of_covered H (z := 𝟙) (reps := xs)
    exact fun a ha => ⟨a,allMem a ha,0,by simp [zpow,pow]⟩

end TreeAdjoiningLanguages.NilpotentCenterReduction
