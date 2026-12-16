import CayleyCutWalls
import FiniteWindowCompactness

namespace MullerSchupp.WallLineCompactness
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Treewidth MullerSchupp.Layers MullerSchupp.NestedWallTree MullerSchupp.CayleyCutWalls
open MullerSchupp.GrammarDifferences (read)
variable {G T : Type} [GroupLaw G] {ev : T → G} {k : Nat}
local notation "𝟙" => GroupLaw.one
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv

def SplitsLines (m : Marking ev) (C : Chosen ev k) : Prop :=
  ∀ line : Int → G, (∀ i, Edge ev (line i) (line (i+1))) →
    (∀ i j, dist m.norm (line i) (line j)=(j-i).natAbs) →
    ∃ w : Wall C, ∃ b : Bool, ∃ n : Nat, ∀ j ≥ n,
      w.val (line (j:Int))=b ∧ w.val (line (-(j:Int)))=(!b)

structure Window (m : Marking ev) (C : Chosen ev k) (n : Nat) where
  route : Int → G
  low : Int
  high : Int
  roomL : low ≤ -(n:Int)
  roomR : (n:Int) ≤ high
  origin : route 0=𝟙
  edge : ∀ i, low≤i → i<high → Edge ev (route i) (route (i+1))
  geo : ∀ i, low≤i → i≤high → ∀ j, low≤j → j≤high → dist m.norm (route i) (route j)=(j-i).natAbs
  clean : ∀ w : Wall C, w.val (route low) ≠ w.val (route high) →
    ∀ i, -(n:Int) ≤ i → i < (n:Int) → w.val (route i)=w.val (route (i+1))

private theorem enough_blocks (bad : List Nat) (bound : Nat) (len : bad.length≤bound) :
    ∃ b, b≤bound ∧ b ∉ bad := by
  classical
  apply Classical.byContradiction
  intro no
  have incl : List.range (bound+1) ⊆ bad := by
    intro b hb; apply Classical.byContradiction; exact fun miss => no ⟨b,by have := List.mem_range.mp hb; omega,miss⟩
  have total := (List.nodup_range (n := bound+1)).length_le_of_subset incl
  rw [List.length_range] at total; omega

private theorem flat_length {A B : Type} (l : List A) (f : A → List B) {K : Nat}
    (limit : ∀ a ∈ l, (f a).length ≤ K) : (l.flatMap f).length≤l.length*K := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := limit a (by simp)
    have s := ih (fun b hb => limit b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

private theorem xor_ne {a b c : Bool} (ne : a≠b) : (a ^^ c) ≠ (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem from_long (m : Marking ev) (C : Chosen ev k) (R n : Nat) (w : List T)
    (short : w.length=m.norm.len (read ev w)) (few : depth (system C) (atPoint (invariant C) (read ev w)) ≤ R)
    (long : (R*k+1)*(2*n+3) ≤ w.length) : Nonempty (Window m C n) := by
  classical
  let ls := support (system C) (atPoint (invariant C) (read ev w))
  let borders := fun v : Wall C => (C.boundary v.property).choose
  have caps (v : Wall C) : (borders v).length≤k := (C.boundary v.property).choose_spec.1
  let D := 2*n+3
  let bad := ls.flatMap fun v => (borders v).map (fun edge => m.norm.len edge.1 / D)
  have bl : bad.length ≤ R*k := Nat.le_trans (flat_length ls _ (fun v _ => by simpa using caps v))
    (Nat.mul_le_mul_right k few)
  obtain ⟨b,hb,missing⟩ := enough_blocks bad (R*k) bl
  let mid := b*D+n+1
  have space := Nat.le_trans (Nat.mul_le_mul_right D (Nat.succ_le_succ hb)) long
  rw [Nat.succ_mul] at space
  have margin : mid+n+1≤w.length := by dsimp [mid,D] at *; omega
  let low := -(mid:Int)
  let high := (w.length:Int)-(mid:Int)
  let idx := fun i : Int => ((mid:Int)+i).toNat
  let pt := fun i : Nat => read ev (w.take i)
  let shift := ι (pt mid)
  let path := fun i => shift ⋆ pt (idx i)
  have range (i : Int) (lo : low≤i) (hi : i≤high) : idx i≤w.length ∧ (idx i:Int)=(mid:Int)+i := by
    dsimp [low,high,idx] at *; omega
  have baseEdge (i : Nat) (hi : i<w.length) : Edge ev (pt i) (pt (i+1)) :=
    ⟨w[i],by dsimp only [pt]; rw [List.take_succ_eq_append_getElem hi,MullerSchupp.GrammarDifferences.read_append]; simp [MullerSchupp.GrammarDifferences.read]⟩
  have edge (i : Int) (lo : low≤i) (hi : i<high) : Edge ev (path i) (path (i+1)) := by
    have h₁ := range i lo (by omega); have h₂ := range (i+1) (by omega) (by omega)
    have next : idx (i+1)=idx i+1 := by omega
    obtain ⟨t,ht⟩ := baseEdge (idx i) (by omega)
    exact ⟨t,by dsimp [path]; rw [next,ht,GroupLaw.assoc]⟩
  have roomL : low ≤ -(n:Int) := by dsimp [low,mid]; omega
  have roomR : (n:Int) ≤ high := by dsimp [high]; omega
  have origin : path 0=𝟙 := by simp [path,idx,shift]
  refine ⟨⟨path,low,high,roomL,roomR,origin,edge,?_,?_⟩⟩
  · intro i li hi j lj hj
    obtain ⟨ci,vi⟩ := range i li hi
    obtain ⟨cj,vj⟩ := range j lj hj
    dsimp only [path]
    rw [dist_translate]
    by_cases ij : i≤j
    · rw [segment_exact m w short (show idx i≤idx j by omega) cj]; omega
    · rw [dist_symm,segment_exact m w short (show idx j≤idx i by omega) ci]; omega
  · intro v separates i li hi
    apply Classical.byContradiction; intro cross
    let shifted := pull (invariant C) shift v
    have act (g : G) : shifted.val g=(v.val (shift ⋆ g) ^^ v.val shift) :=
      pull_side (invariant C) shift v g
    have leftIndex : idx low=0 := by dsimp [idx,low]; omega
    have rightIndex : idx high=w.length := by dsimp [idx,high]; omega
    have begin : path low = shift := by simp [path,leftIndex,pt]
    have finish : path high = shift ⋆ read ev w := by simp [path,rightIndex,pt]
    rw [begin,finish] at separates
    have listed : shifted ∈ ls := by
      apply ((support_spec (system C) (atPoint (invariant C) (read ev w))).2 shifted).mpr
      change shifted.val (read ev w)=true
      rw [act]; cases a : v.val shift <;> cases e : v.val (shift ⋆ read ev w) <;> simp_all
    have h₁ := range i (by omega) (by omega)
    have h₂ := range (i+1) (by omega) (by omega)
    have next : idx (i+1)=idx i+1 := by omega
    have diff : shifted.val (pt (idx i)) ≠ shifted.val (pt (idx i+1)) := by
      rw [act,act,← next]; exact xor_ne cross
    have arc := (C.boundary shifted.property).choose_spec.2 (pt (idx i),pt (idx i+1))
      (baseEdge _ (by omega)) diff
    have blocked : m.norm.len (pt (idx i))/D ∈ bad := List.mem_flatMap.mpr
      ⟨shifted,listed,List.mem_map.mpr ⟨_,arc,rfl⟩⟩
    rw [prefix_minimal m w short h₁.1] at blocked
    have inBlock : idx i / D = b := by
      have loB : b*D ≤ idx i := by dsimp [mid] at h₁; omega
      have hiB : idx i < (b+1)*D := by
        rw [Nat.succ_mul]
        have midEq : (mid:Int) = (b*D:Nat)+(n:Int)+1 := by dsimp [mid]
        have di : D=2*n+3 := rfl
        omega
      have pos : 0<D := by dsimp [D]; omega
      exact Nat.le_antisymm (by have := (Nat.div_lt_iff_lt_mul pos).mpr hiB; omega)
        ((Nat.le_div_iff_mul_le pos).mpr loB)
    exact missing (inBlock ▸ blocked)

theorem Window.radius {m : Marking ev} {C : Chosen ev k} {n : Nat}
    (W : Window m C n) (i : Int) (lo : W.low≤i) (hi : i≤W.high) : m.norm.len (W.route i)=i.natAbs := by
  have e := W.geo 0 (by have := W.roomL; omega) (by have := W.roomR; omega) i lo hi
  rw [W.origin] at e
  have invUnit : ι (𝟙 : G)=𝟙 := (PathGrowth.inv_unique (GroupLaw.one_mul _)).symm
  simpa [dist,invUnit] using e

private theorem boundary_radius (m : Marking ev) (C : Chosen ev k) (v : Wall C) :
    ∃ B, ∀ x y, Edge ev x y → v.val x≠v.val y → m.norm.len x≤B := by
  obtain ⟨bs,_,cover⟩ := C.boundary v.property
  let sizes := bs.map (fun e => m.norm.len e.1)
  have little {l : List Nat} {e} (h : e ∈ l) : e ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons x l ih => rcases List.mem_cons.mp h with rfl|h <;> simp_all <;> omega
  exact ⟨sizes.sum,fun x y edge diff => little (List.mem_map.mpr ⟨(x,y),cover _ edge diff,rfl⟩)⟩

private theorem contradiction_of_windows (m : Marking ev) (C : Chosen ev k) (splits : SplitsLines m C)
    (windows : ∀ n, Nonempty (Window m C n)) : False := by
  classical
  let W := fun n => Classical.choice (windows n)
  let sample (n j : Nat) := if j≤n then ((W n).route (j:Int),(W n).route (-(j:Int))) else (𝟙,𝟙)
  let choices (j : Nat) := (finiteBall m 𝟙 j).flatMap (fun x => (finiteBall m 𝟙 j).map (x,·))
  have cover (n j : Nat) : sample n j ∈ choices j := by
    have pair {x y : G} (hx : x ∈ finiteBall m 𝟙 j) (hy : y ∈ finiteBall m 𝟙 j) :
        (x,y) ∈ choices j := List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    by_cases use : j≤n
    · simp only [sample,ite_eq_left use]
      have valid (i : Int) (cap : i.natAbs≤j) : (W n).route i ∈ finiteBall m 𝟙 j := by
        apply contains_ball
        have geo := (W n).geo 0 (by have := (W n).roomL; omega) (by have := (W n).roomR; omega)
          i (by have := (W n).roomL; omega) (by have := (W n).roomR; omega)
        rw [(W n).origin,Int.sub_zero] at geo
        exact Nat.le_trans (Nat.le_of_eq geo) cap
      exact pair (valid _ (by omega)) (valid _ (by omega))
    · simp only [sample,ite_eq_right use]
      have unit := contains_ball m 𝟙 𝟙 j (by simp)
      exact pair unit unit
  obtain ⟨limit,frequent⟩ := MullerSchupp.FiniteWindowCompactness.diagonal choices sample cover
  let line : Int → G := fun i => match i with
    | .ofNat j => (limit j).1
    | .negSucc j => (limit (j+1)).2
  have coincides (cap : Nat) : ∃ n ≥ cap, ∀ i : Int, i.natAbs≤cap → (W n).route i=line i := by
    obtain ⟨n,far,eq⟩ := frequent (cap+1) cap
    refine ⟨n,far,?_⟩
    intro i hi
    cases i with
    | ofNat j =>
      change j≤cap at hi
      have good : j≤n := by omega
      exact congrArg Prod.fst (by simpa only [sample,ite_eq_left good] using eq j (by omega))
    | negSucc j =>
      have good : j+1≤n := by omega
      exact congrArg Prod.snd (by simpa only [sample,ite_eq_left good] using eq (j+1) (by omega))
  have edge (i : Int) : Edge ev (line i) (line (i+1)) := by
    obtain ⟨n,far,eq⟩ := coincides (i.natAbs+2)
    rw [← eq i (by omega),← eq (i+1) (by omega)]
    exact (W n).edge i (by have := (W n).roomL; omega) (by have := (W n).roomR; omega)
  have geo (i j : Int) : dist m.norm (line i) (line j)=(j-i).natAbs := by
    obtain ⟨n,far,eq⟩ := coincides (i.natAbs+j.natAbs)
    rw [← eq i (by omega),← eq j (by omega)]
    exact (W n).geo i (by have := (W n).roomL; omega) (by have := (W n).roomR; omega)
      j (by have := (W n).roomL; omega) (by have := (W n).roomR; omega)
  obtain ⟨v,b,t,ends⟩ := splits line edge geo
  obtain ⟨B,bounded⟩ := boundary_radius m C v
  let s := max t B + 2
  obtain ⟨n,far,eq⟩ := coincides s
  let f := fun i => v.val ((W n).route i)
  have left := (W n).roomL; have right := (W n).roomR
  have distant (i : Int) (lo : (W n).low≤i) (hi : i<(W n).high) (away : B<i.natAbs) : f i=f (i+1) := by
    apply Classical.byContradiction; intro diff
    have bound := bounded _ _ ((W n).edge i lo hi) diff
    rw [(W n).radius i lo (by omega)] at bound; omega
  have endL : f (W n).low=f (-(s:Int)) :=
    MullerSchupp.FiniteWindowCompactness.along (by omega) fun i lo hi => distant i lo (by omega) (by dsimp [s] at hi; omega)
  have endR : f (s:Int)=f (W n).high :=
    MullerSchupp.FiniteWindowCompactness.along (by omega) fun i lo hi => distant i (by omega) hi (by dsimp [s] at lo; omega)
  have pair := ends s (by dsimp [s]; omega)
  have split : f (-(s:Int)) ≠ f (s:Int) := by
    dsimp [f]; rw [eq _ (by omega),eq _ (by omega),pair.1,pair.2]; cases b <;> decide
  have different : f (W n).low ≠ f (W n).high := by rw [endL,← endR]; exact split
  apply split
  exact MullerSchupp.FiniteWindowCompactness.along (by omega) (fun i lo hi => (W n).clean v different i (by omega) (by omega))

theorem proper_of_splits (m : Marking ev) (C : Chosen ev k) (splits : SplitsLines m C) :
    ProperWalls (invariant C) := by
  classical
  intro R
  apply Classical.byContradiction
  intro no
  apply contradiction_of_windows m C splits
  intro n
  let L := (R*k+1)*(2*n+3)
  obtain ⟨g,depthSmall,missing⟩ : ∃ g, depth (system C) (atPoint (invariant C) g) ≤ R ∧ g ∉ finiteBall m 𝟙 L := by
    have bad : ¬ ∀ g, depth (system C) (atPoint (invariant C) g) ≤ R → g ∈ finiteBall m 𝟙 L := fun all => no ⟨_,all⟩
    simpa using bad
  obtain ⟨w,eq,short⟩ := m.shortest g
  rw [← eq] at depthSmall short missing
  apply from_long m C R n w short depthSmall
  apply Classical.byContradiction
  intro small
  apply missing; apply contains_ball
  have invUnit : ι (𝟙 : G)=𝟙 := (PathGrowth.inv_unique (GroupLaw.one_mul _)).symm
  simp [dist,invUnit,← short]; omega

end MullerSchupp.WallLineCompactness
