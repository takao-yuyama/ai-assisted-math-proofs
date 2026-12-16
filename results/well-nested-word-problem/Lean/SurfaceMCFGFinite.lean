import SurfaceMCFGSpectrum
import SurfaceMCFGBinary
import ThreeTreeBias

/-! Compilation of the surface length/area spectrum into a finite, binary,
ordinary weighted context-free grammar. -/

namespace WellNestedWordProblem.SurfaceMCFG
open WellNestedWordProblem.ThreeTree WellNestedWordProblem.ThreeTree.Grammar
open WellNestedWordProblem.WellNestedInsertion (Slot Rule Raw RawLanguage Tuple single)
open WellNestedWordProblem.SurfaceMCFG.Binary (Point Production Pairs)

abbrev Key (N : Type) (g : Nat) := Option (Slot N (Letter g) × List Nat)

def allLetters (g : Nat) : List (Letter g) :=
  (List.finRange g).flatMap (fun i => [.a i true,.a i false,.b i true,.b i false])

theorem letter_mem (t : Letter g) : t∈allLetters g := by
  cases t with
  | a i s | b i s => cases s <;> exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩

def patterns (K : Nat) := listsUpTo (List.range K) K

theorem Good.member {rs : Rules N g} {s : Slot N (Letter g)} {c : Context (Letter g)}
    (ok : Good rs root K s js c) : js∈patterns K := by
  rw [←ok.pattern]
  exact listsUpTo_full _ _ _ (hole_bound c ok.distinct ok.bounds) (fun j hj => List.mem_range.mpr (ok.bounds j hj))

noncomputable def startProduction (rs : Rules N g) (root : N) : Production (Key N g) :=
  ⟨none,[some (.name root,[0])],⟨0,rootArea rs root⟩⟩

noncomputable def tokenProduction (rs : Rules N g) (root : N) (t : Letter g) (js : List Nat) : Production (Key N g) :=
  ⟨some (.literal t,js),[],⟨visible js (single [t]),potential rs root (.literal t) js (single [t])⟩⟩

noncomputable def internalProduction (rs : Rules N g) (root : N) (π : Rule N (Letter g)) (js : List Nat) : Production (Key N g) :=
  ⟨some (.name π.head,js),(List.finRange π.n).map (fun i => some (π.child i,childPattern π js i)),
   ⟨0,constant rs root π js⟩⟩

noncomputable def table (rs : Rules N g) (root : N) (K : Nat) : List (Production (Key N g)) :=
  startProduction rs root ::
  (allLetters g).flatMap (fun t => (patterns K).map (tokenProduction rs root t)) ++
  rs.flatMap (fun π => (patterns K).map (internalProduction rs root π))

private theorem token_mem (rs : Rules N g) (root : N) (t : Letter g) (hj : js∈patterns K) :
    tokenProduction rs root t js∈table rs root K := by
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨t,letter_mem t,List.mem_map.mpr ⟨js,hj,rfl⟩⟩))

private theorem internal_mem {rs : Rules N g} (root : N) (hπ : π∈rs) (hj : js∈patterns K) :
    internalProduction rs root π js∈table rs root K := by
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨π,hπ,List.mem_map.mpr ⟨js,hj,rfl⟩⟩))

theorem Pairs.maps (M : A→Point→Prop) (l : List B) (key : B→A) (weight : B→Point)
    (h : ∀i∈l,M (key i) (weight i)) : Pairs M (l.map key) (l.map weight) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem point_sum (l : List A) (f : A→Point) :
    Binary.sum (l.map f)=⟨nsum l (fun i => (f i).len),total l (fun i => (f i).cost)⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,Binary.sum,ih]; rfl

private theorem encode_raw {rs : Rules N g} (H : Hypotheses rs root K)
    {s : Slot N (Letter g)} {xs : Tuple (Letter g)} (r : Raw rs s xs)
    {js : List Nat} {c : Context (Letter g)} (good : Good rs root K s js c) :
    Binary.Generates (table rs root K) (some (s,js)) ⟨visible js xs,potential rs root s js xs⟩ := by
  induction r generalizing js c with
  | literal t =>
    simpa [tokenProduction,Binary.sum] using Binary.make_production (token_mem rs root t good.member) .nil
  | prod π hm args kids ih =>
    have e := good.pattern
    subst js
    let js := holes c
    let key := fun i => some (π.child i,childPattern π js i)
    let val := fun i => (⟨visible (childPattern π js i) (args i), potential rs root (π.child i) (childPattern π js i) (args i)⟩ : Point)
    have each := Good.child π hm (H.linear π hm) (H.bounded π hm) args kids good
    have matchKids := Pairs.maps (Binary.Generates (table rs root K)) (List.finRange π.n) key val (fun i _ => ih i (each i))
    have result := Binary.make_production (internal_mem root hm good.member) matchKids
    dsimp [internalProduction] at result
    rw [point_sum] at result
    have z := rule_additive π hm H.sound args kids c good.admissible (good.room H.room) (fun i => (each i).room H.room)
    have w := visible_split π args c
    apply Eq.mp (congrArg (Binary.Generates (table rs root K) (some (.name π.head,holes c))) ?_) result
    exact Point.ext (by simpa [val,js] using w) (by simpa [val,js] using z.symm)

def Meaning (rs : Rules N g) (root : N) : Key N g→Point→Prop
  | none,p => Weighted rs root (.name root) [0] p.len (p.cost-rootArea rs root)
  | some (s,js),p => Weighted rs root s js p.len p.cost

private theorem paired_len {M : A→Point→Prop} (x : Pairs M as ps) : as.length=ps.length := by
  induction x with | nil => rfl | cons _ _ ih => simp [ih]

private theorem paired_at {M : A→Point→Prop} (x : Pairs M as ps) (i : Nat) (hi : i<as.length) :
    M as[i] (ps[i]'(paired_len x ▸ hi)) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons h _ ih => cases i with | zero => exact h | succ i => exact ih i (by simpa using hi)

private theorem meaning_productions {rs : Rules N g} {root : N} {K : Nat}
    (p : Production (Key N g)) (mem : p∈table rs root K) (ps : List Point)
    (kids : Pairs (Meaning rs root) p.children ps) : Meaning rs root p.head (p.point+Binary.sum ps) := by
  rcases List.mem_cons.mp mem with rfl | tail
  · cases kids with | cons kid rem =>
      cases rem
      simp only [Meaning,startProduction,Binary.sum,Point.add_zero,Point.len_add,Point.cost_add,Nat.zero_add] at kid ⊢
      grind
  rcases List.mem_append.mp tail with token | internal
  · obtain ⟨t,_,ts⟩ := List.mem_flatMap.mp token
    obtain ⟨js,_,rfl⟩ := List.mem_map.mp ts
    cases kids
    simpa [tokenProduction,Meaning,Binary.sum] using Weighted.literal (rs := rs) (root := root) t js
  · obtain ⟨π,hm,ts⟩ := List.mem_flatMap.mp internal
    obtain ⟨js,_,rfl⟩ := List.mem_map.mp ts
    have hlen := paired_len kids
    simp [internalProduction] at hlen
    let v := fun i : Fin π.n => ps[i.val]'(by omega)
    have vs : (List.finRange π.n).map v=ps := by
      apply List.ext_getElem <;> simp_all [v]
    have ds (i : Fin π.n) : Weighted rs root (π.child i) (childPattern π js i) (v i).len (v i).cost := by
      have a := paired_at kids i.val (by simp [internalProduction])
      simpa [internalProduction,v,Meaning] using a
    rw [←vs,point_sum]
    simpa [internalProduction,Meaning] using Weighted.prod π hm js (fun i => (v i).len) (fun i => (v i).cost) ds

/-- A specific finite table gives exactly the surface grammar's length/area pairs. -/
theorem binary_spectrum {rs : Rules N g} (H : Hypotheses rs root K) (p : Point) :
    (∃w,RawLanguage rs root w ∧ w.length=p.len ∧ area w=p.cost) ↔
      Binary.Generates (table rs root K) none p := by
  constructor
  · rintro ⟨w,⟨xs,h,rfl⟩,l,z⟩
    have entry := encode_raw H h (root_good H.positive)
    have tree := Binary.make_production (show startProduction rs root∈table rs root K by simp [table])
      (Binary.Pairs.cons entry Binary.Pairs.nil)
    have eq : (startProduction rs root).point+Binary.sum [⟨visible [0] xs,potential rs root (.name root) [0] xs⟩]=p := by
      apply Point.ext <;> simp [startProduction,Binary.sum,visible,root_potential H h,l,z] <;> omega
    rwa [eq] at tree
  · intro h
    exact (spectrum H _ _).mpr (Binary.generated_interpret (Meaning rs root) meaning_productions h)

end WellNestedWordProblem.SurfaceMCFG
