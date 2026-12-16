import CyclicPathGrammar
import CyclicWeightCoordinates

/-! The finite-state product for checked coset paths, emitting the original
atom labels. No context-free language closure theorem is needed. -/

namespace TreeAdjoiningLanguages.VirtuallyCyclicCheckedPaths
open MullerSchupp.CheckedPathLanguages TreeAdjoiningLanguages.CyclicPathGrammar MullerSchupp.CyclicWeightCoordinates MullerSchupp.GroupComparisons MullerSchupp.FiniteCFGAssembly MullerSchupp.HeadSimulation

variable {G Q A T B : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv

variable {alphabet : List G}
abbrev Rep (f : Frame (Generated alphabet)) := {r : G // r ∈ f.reps}
abbrev State (Q : Type) (f : Frame (Generated alphabet)) := Option (Q × Bool × Rep f)
abbrev Token (Q A : Type) := MullerSchupp.CheckedPathLanguages.Edge Q A

private def possible (f : Frame (Generated alphabet)) (r g t : G) :=
  ∃ i, f.allowed i ∧ r ⋆ g = f.exp i ⋆ t

private noncomputable def offset (f : Frame (Generated alphabet)) (r g t : G) : Int := by
  classical
  exact if h : possible f r g t then Classical.choose h else 0

private theorem offset_spec (f : Frame (Generated alphabet)) {r g t : G} (h : possible f r g t) :
    f.allowed (offset f r g t) ∧ r ⋆ g = f.exp (offset f r g t) ⋆ t := by
  simpa [offset,h] using Classical.choose_spec h

private def unitRep (f : Frame (Generated alphabet)) : Rep f := ⟨𝟙,f.one_rep⟩

inductive Tracker (f : Frame (Generated alphabet)) (tab : Table G Q) (v : A → G)
    (weight : Token Q A → G) (goal : G) (last : Q) : TreeAdjoiningLanguages.CyclicPathGrammar.Edge (State Q f) A where
  | read {r t : Rep f} (seen : Bool) (arr : tab.edge p (v a) q)
      (move : possible f r.val (weight ⟨p,a,q⟩) t.val) :
      Tracker f tab v weight goal last (some (p,seen,r))
        (offset f r.val (weight ⟨p,a,q⟩) t.val) (some a) (some (q,true,t))
  | finish {r : Rep f} (move : possible f r.val (ι goal) 𝟙) :
      Tracker f tab v weight goal last (some (last,true,r)) (offset f r.val (ι goal) 𝟙) none none

private def Ends (f : Frame (Generated alphabet)) (tab : Table G Q) (v : A → G)
    (weight : Token Q A → G) (goal : G) (last : Q) (s : State Q f) (k : Int) (w : List A) : Prop :=
  match s with
  | none => k = 0 ∧ w = []
  | some (p,seen,r) =>
    ∃ es, Chain tab v p es last ∧ es.map MullerSchupp.CheckedPathLanguages.Edge.label = w ∧ (seen = true ∨ es ≠ []) ∧
      r.val ⋆ (MullerSchupp.CheckedPathLanguages.wordProduct weight es ⋆ ι goal) = f.exp k

private theorem tracker_sound (f : Frame (Generated alphabet)) (tab : Table G Q) (v : A → G)
    (weight : Token Q A → G) (goal : G) (last : Q) {s t : State Q f} {k : Int} {w : List A}
    (walk : Walk (Tracker f tab v weight goal last) s k w t) (endEq : t = none) :
    Ends f tab v weight goal last s k w := by
  induction walk with
  | nil => subst endEq; exact ⟨rfl,rfl⟩
  | cons arc _ ih =>
    cases arc with
    | @read p a q r t seen arr move =>
      obtain ⟨es,chain,labels,_,weighed⟩ := ih endEq
      refine ⟨⟨p,a,q⟩::es,.cons arr chain,by simpa using labels,Or.inr (by simp),?_⟩
      rw [MullerSchupp.CheckedPathLanguages.wordProduct,f.add]
      calc
        r.val ⋆ (weight ⟨p,a,q⟩ ⋆ MullerSchupp.CheckedPathLanguages.wordProduct weight es ⋆ ι goal) =
            (r.val ⋆ weight ⟨p,a,q⟩) ⋆ (MullerSchupp.CheckedPathLanguages.wordProduct weight es ⋆ ι goal) := by simp [GroupLaw.assoc]
        _ = _ := by rw [(offset_spec f move).2,GroupLaw.assoc,weighed]
    | @finish r move =>
      obtain ⟨rfl,rfl⟩ := ih endEq
      refine ⟨[],.nil _,rfl,Or.inl rfl,?_⟩
      simpa [MullerSchupp.CheckedPathLanguages.wordProduct] using (offset_spec f move).2

private theorem lift_walk (f : Frame (Generated alphabet)) (tab : Table G Q) (v : A → G)
    (weight : Token Q A → G) (inside : ∀ x, Generated alphabet (weight x)) (goal : G) (last : Q)
    {p q : Q} {es : List (Token Q A)} (chain : Chain tab v p es q) (r : Rep f) (seen : Bool) :
    ∃ k, ∃ t : Rep f, f.allowed k ∧ r.val ⋆ MullerSchupp.CheckedPathLanguages.wordProduct weight es = f.exp k ⋆ t.val ∧
      Walk (Tracker f tab v weight goal last) (some (p,seen,r)) k (es.map MullerSchupp.CheckedPathLanguages.Edge.label)
        (some (q,seen || !es.isEmpty,t)) := by
  induction chain generalizing r seen with
  | nil =>
    exact ⟨0,r,f.allow_zero,by simp [MullerSchupp.CheckedPathLanguages.wordProduct,f.zero],by simpa using Walk.nil _⟩
  | @cons p a m es q arr _ ih =>
    let x : Token Q A := ⟨p,a,m⟩
    obtain ⟨t,ht,i,allowed,eq⟩ := f.cover _ (.mul (f.inGroup r r.property) (inside x))
    let t' : Rep f := ⟨t,ht⟩
    have poss : possible f r.val (weight x) t'.val := ⟨i,allowed,eq⟩
    have rule := offset_spec f poss
    obtain ⟨j,z,aj,rest,walk⟩ := ih t' true
    refine ⟨_,z,f.allow_add rule.1 aj,?_,?_⟩
    · change r.val ⋆ (weight x ⋆ MullerSchupp.CheckedPathLanguages.wordProduct weight es) = _
      rw [← GroupLaw.assoc,rule.2,GroupLaw.assoc,rest,f.add,GroupLaw.assoc]
    · have edge := Tracker.read (weight := weight) (goal := goal) (last := last) seen arr poss
      simpa [x] using Walk.cons edge walk

private theorem closes (f : Frame (Generated alphabet)) {k : Int} {r goal : G}
    (allowed : f.allowed k) (eq : goal = f.exp k ⋆ r) :
    ∃ _move : possible f r (ι goal) 𝟙, k + offset f r (ι goal) 𝟙 = 0 := by
  have cancels : f.exp k ⋆ (r ⋆ ι goal) = 𝟙 := by rw [← GroupLaw.assoc,← eq]; simp
  have negative : f.exp (-k) ⋆ f.exp k = 𝟙 := by rw [← f.add,show -k+k=0 by omega,f.zero]
  have move : possible f r (ι goal) 𝟙 := by
    refine ⟨-k,f.allow_neg allowed,?_⟩
    calc r ⋆ ι goal = (f.exp (-k) ⋆ f.exp k) ⋆ (r ⋆ ι goal) := by simp [negative]
         _ = _ := by rw [GroupLaw.assoc,cancels]
  refine ⟨move,f.kernel _ (f.allow_add allowed (offset_spec f move).1) ?_⟩
  rw [f.add]
  have z := (offset_spec f move).2
  rw [GroupLaw.mul_one] at z
  rw [← z]
  exact cancels

theorem tracker_iff (f : Frame (Generated alphabet)) (tab : Table G Q) (v : A → G)
    (weight : Token Q A → G) (inside : ∀ x, Generated alphabet (weight x)) (goal : G)
    (p q : Q) (w : List A) :
    Walk (Tracker f tab v weight goal q) (some (p,false,unitRep f)) 0 w none ↔
      ∃ es, Chain tab v p es q ∧ es ≠ [] ∧ es.map MullerSchupp.CheckedPathLanguages.Edge.label = w ∧
        MullerSchupp.CheckedPathLanguages.wordProduct weight es = goal := by
  constructor
  · intro run
    obtain ⟨es,chain,labels,seen,total⟩ := tracker_sound f tab v weight goal q run rfl
    refine ⟨es,chain,by simpa using seen,labels,?_⟩
    simp [unitRep,f.zero] at total
    calc MullerSchupp.CheckedPathLanguages.wordProduct weight es = (MullerSchupp.CheckedPathLanguages.wordProduct weight es ⋆ ι goal) ⋆ goal := by simp [GroupLaw.assoc]
         _ = goal := by simp [total]
  · rintro ⟨es,chain,pos,rfl,gw⟩
    obtain ⟨k,r,allowed,eq,run⟩ := lift_walk f tab v weight inside goal q chain (unitRep f) false
    have hit : goal = f.exp k ⋆ r.val := by simpa [unitRep,gw] using eq
    obtain ⟨move,hk⟩ := closes f allowed hit
    have final := Walk.cons (Tracker.finish (tab := tab) (v := v) (weight := weight) (last := q) move) (Walk.nil _)
    have touched : (false || !es.isEmpty) = true := by cases es <;> simp_all
    rw [touched] at run
    simpa [hk] using run.append final


private theorem le_sum (xs : List Nat) {n : Nat} (member : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · simp
    · have := ih tail; simp only [List.sum_cons]; omega

private def stateList (f : Frame (Generated alphabet)) (qs : List Q) : List (State Q f) :=
  none :: (qs.flatMap fun q => [false,true].flatMap fun flag => f.reps.attach.map fun r => some (q,flag,r))

private theorem finite_states (f : Frame (Generated alphabet)) (qs : List Q) (allQ : ∀ q, q ∈ qs)
    (s : State Q f) : s ∈ stateList f qs := by
  cases s with
  | none => simp [stateList]
  | some s => obtain ⟨q,b,r⟩ := s; cases b <;> simp [stateList,List.mem_flatMap,allQ]

theorem tracker_cfl (f : Frame (Generated alphabet)) (tab : Table G Q) (v : A → G)
    (weight : Token Q A → G) (inside : ∀ x, Generated alphabet (weight x)) (goal : G)
    (qs : List Q) (as : List A) (allQ : ∀ q, q ∈ qs) (allA : ∀ a, a ∈ as) (p q : Q) :
    IsContextFree (fun w => ∃ es, Chain tab v p es q ∧ es ≠ [] ∧ es.map MullerSchupp.CheckedPathLanguages.Edge.label = w ∧
      MullerSchupp.CheckedPathLanguages.wordProduct weight es = goal) := by
  let weights := ι goal :: (edgeList qs as).map weight
  let values := f.reps.flatMap fun r => weights.flatMap fun g => f.reps.map fun t => (offset f r g t).natAbs
  let M := values.sum
  have bound (r t : G) (hr : r ∈ f.reps) (ht : t ∈ f.reps) (g : G) (hg : g ∈ weights) :
      Bounded M (offset f r g t) := by
    have h := le_sum values (List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩)
    change (offset f r g t).natAbs ≤ M at h
    unfold Bounded
    have lo := Int.le_natAbs (a := -(offset f r g t))
    rw [Int.natAbs_neg] at lo
    have hi := Int.le_natAbs (a := offset f r g t)
    omega
  have small : ∀ s k a t, Tracker f tab v weight goal q s k a t → Bounded M k := by
    intro s k a t step
    cases step with
    | @read p a m r t seen arr move =>
      exact bound r t r.property t.property (weight ⟨p,a,m⟩) (by
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,edgeList_all allQ allA _,rfl⟩))
    | @finish r move => exact bound r 𝟙 r.property f.one_rep (ι goal) (by simp [weights])
  have cf := weighted_cfl (edge := Tracker f tab v weight goal q) (stateList f qs)
    (finite_states f qs allQ) M small (some (p,false,unitRep f)) none 0 (by unfold Bounded; omega)
  exact isContextFree_congr (tracker_iff f tab v weight inside goal p q) cf

/-- Direct checked path grammars for every coset block, including finite
groups, invalid target cosets and the nonempty-path restriction. -/
theorem direct_path_cfl {tab : Table G Q} {v : A → G} (geo : Geometry tab v B)
    (qs : List Q) (as : List A) (allQ : ∀ q, q ∈ qs) (allA : ∀ a, a ∈ as)
    (e : Evaluation T G) (mulEq : e.mul = GroupLaw.mul) (s : Spec Q A) :
    IsContextFree (fun xs => Path e tab v s.first s.last (v s.target) xs) := by
  classical
  let target := MullerSchupp.CheckedPathLanguages.weight geo.rep s.first (v s.target) s.last
  let H := geo.subgroup (geo.block s.first)
  by_cases inside : H.mem target
  · let f := edgeValue geo (geo.block s.first)
    let edges := edgeList qs as
    let letters := target :: edges.map f
    have allEdge (x) : x ∈ edges := edgeList_all allQ allA x
    have gen (x) : Generated letters (f x) :=
      .letter (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,allEdge x,rfl⟩))
    have members : ∀ g ∈ letters, H.mem g := by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact inside
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp later
        unfold f edgeValue
        split
        next ok =>
          have h := geo.edgeWeight ok.2
          change (geo.subgroup (geo.block s.first)).mem _
          rw [← ok.1]
          exact h
        next => exact H.one
    obtain ⟨frame⟩ := frame_of_virtually_cyclic (geo.localVC (geo.block s.first) letters members)
    have cf := tracker_cfl frame tab v f gen target qs as allQ allA s.first s.last
    apply isContextFree_congr _ cf
    intro w
    constructor
    · rintro ⟨es,chain,pos,rfl,val⟩
      have h := (telescopes geo chain _ rfl).symm.trans val
      have total := weight_inj geo.rep s.first s.last h
      rw [← total]
      exact chain_path mulEq chain pos
    · intro path
      obtain ⟨es,chain,pos,labels,val⟩ := path_lift mulEq path
      refine ⟨es,chain,pos,labels,?_⟩
      rw [telescopes geo chain _ rfl,labels,val]
  · apply isContextFree_congr (L := fun _ : List A => False) _ (empty_cfl A)
    intro w
    constructor
    · exact False.elim
    · intro path
      obtain ⟨es,chain,_,rfl,val⟩ := path_lift mulEq path
      apply inside
      change (geo.subgroup (geo.block s.first)).mem (MullerSchupp.CheckedPathLanguages.weight geo.rep s.first (v s.target) s.last)
      exact val ▸ chain_weight_mem geo chain

theorem direct_local_cfg {atoms states : Nat} {tab : Table G (Fin states)} {v : Fin atoms → G}
    (geo : Geometry tab v B) (e : Evaluation T G) (mulEq : e.mul = GroupLaw.mul) (s : Spec (Fin states) (Fin atoms)) :
    Nonempty (LocalCFG e tab v s) := by
  obtain ⟨n,r,start,spec⟩ := direct_path_cfl geo (List.finRange states) (List.finRange atoms)
    List.mem_finRange List.mem_finRange e mulEq s
  exact ⟨⟨n,r,start,spec⟩⟩

theorem direct_finite_cfg {letters atoms states : Nat} {N : Type}
    {e : Evaluation (Fin letters) G} {rules : HeadRules N (Fin letters)}
    {tab : Table G (Fin states)} {plan : Plan N G (Fin states)} {v : Fin atoms → G}
    (geo : Geometry tab v B) (mulEq : e.mul = GroupLaw.mul) (names : Naming e tab v)
    (cert : Certificates e rules tab plan) (start : N) (requested : e.one ∈ plan.gaps start)
    (root : plan.result start e.one = e.one)
    (original : ∀ w, e.value w = e.one → ∃ u v, Head rules start u v ∧ u ++ v = w) :
    ∃ v, ∃ productions : List (Symbol (Fin atoms) (Fin states) (Fin v) ×
                                Rhs (Fin letters) (Symbol (Fin atoms) (Fin states) (Fin v))),
      ∃ startAtom : Fin atoms, ∀ w, Tree (inList productions) (.inl startAtom) w ↔ e.value w = e.one := by
  exact finite_cfg_of_local_grammars names (direct_local_cfg geo e mulEq) cert start requested root original

end TreeAdjoiningLanguages.VirtuallyCyclicCheckedPaths
