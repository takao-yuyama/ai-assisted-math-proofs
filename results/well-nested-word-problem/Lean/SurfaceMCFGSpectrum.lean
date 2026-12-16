import SurfaceMCFGWeights

/-! An exact additive description of the (length, signed area) spectrum.
The constructors are those of a finite-state ranked tree grammar after discarding
unreachable patterns. -/

namespace WellNestedWordProblem.SurfaceMCFG
open WellNestedWordProblem.ThreeTree WellNestedWordProblem.ThreeTree.Grammar
open WellNestedWordProblem.WellNestedInsertion (Slot Rule Raw RawLanguage Tuple single)

def visible (js : List Nat) (xs : Tuple (Letter g)) := nsum js (fun i => (xs i).length)

private theorem count_units (w : List T) : nsum w (fun _ => 1)=w.length := by
  induction w with | nil => rfl | cons t l ih => simp [ih]; omega

theorem visible_split (π : Rule N (Letter g)) (args : Fin π.n → Tuple (Letter g)) (c : Context (Letter g)) :
    nsum (List.finRange π.n) (fun i => visible (childPattern π (holes c) i) (args i))=
     visible (holes c) (π.eval args) := by
  simpa [visible,markWeight,count_units,childPattern,holes_focus] using child_weights π args (fun _ => 1) c

structure Good (rs : Rules N g) (root : N) (K : Nat) (s : Slot N (Letter g)) (js : List Nat)
    (c : Context (Letter g)) : Prop where
  admissible : Admits rs root c s
  pattern : holes c=js
  distinct : (holes c).Nodup
  bounds : ∀ j∈holes c,j<K

theorem Good.child {rs : Rules N g} {root : N} {js : List Nat} {K : Nat}
    {c : Context (Letter g)} (π : Rule N (Letter g)) (hm : π∈rs)
    (linear : π.Linear) (cap : RuleBound K π) (args : Fin π.n→Tuple (Letter g)) (kids : ∀i,Raw rs (π.child i) (args i))
    (parent : Good rs root K (.name π.head) js c) (i : Fin π.n) :
    Good rs root K (π.child i) (childPattern π js i) (focus π args i c) :=
  ⟨focus_admits π hm args kids i parent.admissible,
   (holes_focus ..).trans (congrArg (fun l => childPattern π l i) parent.pattern),
   focus_linear π linear args i c parent.distinct,focus_bound π cap args i c⟩

theorem Good.room {rs : Rules N g} {root : N} {s : Slot N (Letter g)} {js : List Nat} {K : Nat}
    {c : Context (Letter g)} (ok : Good rs root K s js c) (cap : 2^(2*K)≤g) : 2^(2*js.length)≤g := by
  have h := hole_bound c ok.distinct ok.bounds
  rw [ok.pattern] at h
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) cap

inductive Weighted (rs : Rules N g) (root : N) : Slot N (Letter g) → List Nat → Nat → Int → Prop
  | literal (t : Letter g) (js : List Nat) : Weighted rs root (.literal t) js
      (visible js (single [t])) (potential rs root (.literal t) js (single [t]))
  | prod (π : Rule N (Letter g)) (hm : π∈rs) (js : List Nat) (l : Fin π.n→Nat) (z : Fin π.n→Int)
      (kids : ∀ i, Weighted rs root (π.child i) (childPattern π js i) (l i) (z i)) :
      Weighted rs root (.name π.head) js (nsum (List.finRange π.n) l)
      (constant rs root π js + total (List.finRange π.n) z)

structure Hypotheses (rs : Rules N g) (root : N) (K : Nat) : Prop where
  positive : 0<K
  room : 2^(2*K)≤g
  bounded : ∀π∈rs,RuleBound K π
  linear : ∀π∈rs,π.Linear
  sound : ∀w,RawLanguage rs root w→Null w

theorem weighted_of_raw {rs : Rules N g} {root : N} {K : Nat} (H : Hypotheses rs root K)
    {s : Slot N (Letter g)} {xs : Tuple (Letter g)} (r : Raw rs s xs)
    {js : List Nat} {c : Context (Letter g)} (good : Good rs root K s js c) :
    Weighted rs root s js (visible js xs) (potential rs root s js xs) := by
  induction r generalizing c js with
  | literal t => exact .literal t js
  | prod π hm args kids ih =>
    have pat := good.pattern
    subst js
    have each := Good.child π hm (H.linear π hm) (H.bounded π hm) args kids good
    have add := rule_additive π hm H.sound args kids c good.admissible (good.room H.room) (fun i => (each i).room H.room)
    rw [←visible_split π args c,add]
    exact .prod π hm _ _ _ (fun i => ih i (each i))

theorem raw_of_weighted {rs : Rules N g} {root : N} {K : Nat} (H : Hypotheses rs root K)
    {s : Slot N (Letter g)} {js : List Nat} {l : Nat} {z : Int} (r : Weighted rs root s js l z) :
    ∃ xs, Raw rs s xs ∧ visible js xs=l ∧
      ∀ c,Good rs root K s js c→potential rs root s js xs=z := by
  induction r with
  | literal t js => exact ⟨_,.literal t,rfl,fun _ _ => rfl⟩
  | prod π hm js l z _ ih =>
    let args := fun i => (ih i).choose
    have kids (i) : Raw rs (π.child i) (args i) := (ih i).choose_spec.1
    refine ⟨π.eval args,.prod π hm args kids,?_,?_⟩
    · let c : Context (Letter g) := js.map .inr
      have eq : holes c=js := by simp [c,holes,List.filterMap_map,Function.comp_def]
      rw [←eq,←visible_split π args c,eq]
      exact nsum_eq _ (fun i _ => (ih i).choose_spec.2.1)
    · intro c good
      have pat := good.pattern
      subst js
      have each := Good.child π hm (H.linear π hm) (H.bounded π hm) args kids good
      rw [rule_additive π hm H.sound args kids c good.admissible (good.room H.room) (fun i => (each i).room H.room)]
      congr 2
      funext i
      exact (ih i).choose_spec.2.2 _ (each i)

def startContext (g : Nat) : Context (Letter g) := [.inr 0]

theorem root_good {rs : Rules N g} {root : N} {K : Nat} (pos : 0<K) :
    Good rs root K (.name root) [0] (startContext g) := by
  refine ⟨?_,rfl,by simp [startContext,holes],?_⟩
  · intro xs h
    exact ⟨xs,h,by simp [startContext,plug]⟩
  · simpa [startContext,holes] using pos

noncomputable def rootArea (rs : Rules N g) (root : N) := area (sample rs (.name root) 0)

theorem root_potential {rs : Rules N g} {root : N} {K : Nat} (H : Hypotheses rs root K)
    {xs : Tuple (Letter g)} (h : Raw rs (.name root) xs) :
    potential rs root (.name root) [0] xs = area (xs 0)-rootArea rs root := by
  have ok := root_good (rs := rs) (root := root) H.positive
  have p := potential_eq H.sound ⟨ok.admissible,ok.pattern⟩ (ok.room H.room) h
  simpa [startContext,plug,rootArea] using p.symm

/-- Equality of spectra; ambiguity, deleted components and empty productions
are all allowed in both directions. -/
theorem spectrum {rs : Rules N g} {root : N} {K : Nat} (H : Hypotheses rs root K) (l : Nat) (a : Int) :
    (∃w,RawLanguage rs root w ∧ w.length=l ∧ area w=a) ↔
      Weighted rs root (.name root) [0] l (a-rootArea rs root) := by
  have good := root_good (rs := rs) (root := root) H.positive
  constructor
  · rintro ⟨w,⟨xs,der,rfl⟩,rfl,rfl⟩
    simpa [visible,root_potential H der] using weighted_of_raw H der good
  · intro h
    obtain ⟨xs,der,len,val⟩ := raw_of_weighted H h
    have eq := val _ good
    rw [root_potential H der] at eq
    exact ⟨xs 0,⟨xs,der,rfl⟩,by simpa [visible] using len,by omega⟩

end WellNestedWordProblem.SurfaceMCFG
