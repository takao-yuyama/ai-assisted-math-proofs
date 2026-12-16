import GrammarDifferences
import CosetAtlas

/-! Actual spanning occurrences, their two conjugate subgroup inclusions, and
the fixed frames of a useful head nonterminal. -/

namespace TreeAdjoiningLanguages.HeadFrames

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets TreeAdjoiningLanguages.CosetAtlas MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.HeadRuleLayout
open MullerSchupp.DifferenceRecipes (Generated)

variable {T N G : Type} [GroupLaw G]
variable {h : HeadRules N T} {start : N}

local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

private theorem crossing {A B : N} {L R L' R' : Word T} (sp : Spans h A B L R L' R') :
    Crossing h start A B L R L' R' := by
  cases sp with
  | left rule sib => exact crossing_left rule sib
  | right rule sib => exact crossing_right rule sib
  | wrapOuter rule sib => exact crossing_wrap_outer rule sib
  | wrapInner rule sib => exact crossing_wrap_inner rule sib

def groupOf (P : G → Prop) (closed : MullerSchupp.PathGrowth.SubgroupPredicate P) : Subgroup G :=
  ⟨P,closed.unit,closed.mult,closed.inverse⟩

variable (ev : T → G) (base : Bases h start)
def HG (A : N) : Subgroup G := groupOf _ (Generated.closed (First ev base A))
def KG (A : N) : Subgroup G := groupOf _ (Generated.closed (Middle ev base A))

theorem actual_h {A : N} {u v : Word T} (b : Head h A u v) :
    (HG ev base A).mem (firstDiff ev base A u) := Generated.of ⟨u,v,b,rfl⟩

theorem actual_k {A : N} {p t s : Word T} (ctx : Context h start A p t s) :
    (KG ev base A).mem (gapDiff ev base A t) := Generated.of ⟨p,t,s,ctx,rfl⟩

def secondFrom (A : N) (x : G) : G := ι (T₀ ev base A) ⋆ ι x ⋆ T₀ ev base A ⋆ V ev base A

theorem actual_second {A : N} {u v : Word T} (sound : RootSound ev h start) (tree : Head h A u v) :
    read ev v = secondFrom ev base A (firstDiff ev base A u) := by
  have eq := sandwich ev base sound (base.ctx A) tree
  have undo := congrArg (fun x => ι (T₀ ev base A) ⋆ (ι (read ev u) ⋆ x)) eq
  simpa [secondFrom, firstDiff, U, V, T₀, GroupLaw.assoc] using undo

def actualMiddle (A : N) (t : G) := ∃ p w s, Context h start A p w s ∧ read ev w = t

def output (A : N) (t : G) := U ev base A ⋆ t ⋆ V ev base A

def Bounded (P : G → Prop) (xs : List G) := ∀ x, P x → x ∈ xs

inductive Kind (H K : Subgroup G) where
  | finiteValues (xs : List G) (bound : Bounded H.mem xs)
  | finiteGaps (xs : List G) (bound : Bounded K.mem xs) (largeH : InfiniteSet H.mem)
  | coordinates (a : Axis G) (frame : Coordinate H K a.val)
      (largeH : InfiniteSet H.mem) (largeK : InfiniteSet K.mem) (rank : RankOne H ∨ RankOne K)

omit [GroupLaw G] in
private theorem infinite_of_unbounded {P : G → Prop} (h : ¬ ∃ xs, Bounded P xs) : InfiniteSet P := by
  intro xs
  classical
  apply Classical.byContradiction
  intro no
  exact h ⟨xs, fun x hx => Classical.byContradiction (fun away => no ⟨x,hx,away⟩)⟩

noncomputable def classify (A : N) (sound : RootSound ev h start)
    (rank : InfiniteSet (HG ev base A).mem → InfiniteSet (KG ev base A).mem →
        RankOne (HG ev base A) ∨ RankOne (KG ev base A)) : Kind (HG ev base A) (KG ev base A) := by
  classical
  by_cases Hfinite : ∃ xs, Bounded (HG ev base A).mem xs
  · exact .finiteValues (Classical.choose Hfinite) (Classical.choose_spec Hfinite)
  · have bigH := infinite_of_unbounded Hfinite
    by_cases Kfinite : ∃ xs, Bounded (KG ev base A).mem xs
    · exact .finiteGaps (Classical.choose Kfinite) (Classical.choose_spec Kfinite) bigH
    · have bigK := infinite_of_unbounded Kfinite
      have side := rank bigH bigK
      have choice := coordinate_exists bigH bigK side (fun _ hx _ hy => difference_groups_commute ev base sound hx hy)
      let a := Classical.choose choice
      have ca := Classical.choose_spec choice
      exact .coordinates ⟨a,ca.infinite⟩ ca bigH bigK side

noncomputable def modeOf (A : N) (k : Kind (HG ev base A) (KG ev base A)) : Mode (State G) :=
  match k with
  | .finiteValues .. => .finiteValues
  | .finiteGaps .. => .finiteGaps
  | .coordinates a _ _ _ _ =>
    let mk := tag (blockOf a)
    let f := ι (frame a)
    .coordinates (mk (f ⋆ ι (U ev base A))) (mk f)
      (mk (f ⋆ T₀ ev base A)) (mk (f ⋆ T₀ ev base A ⋆ V ev base A))


private theorem incompatible {H K : Subgroup G} (big : InfiniteSet H.mem) (xs : List G)
    (bound : Bounded K.mem xs) (r : G) (map : ∀ g, H.mem g → K.mem (conj r g)) : False := by
  obtain ⟨x, hx, fresh⟩ := big (xs.map (conj (ι r)))
  exact fresh (List.mem_map.mpr ⟨_, bound _ (map x hx), by simp [← conj_comp, one_conj]⟩)

/-- For each of the four kinds of spanning occurrence, the global group's
right action carries the parent start to the child entrance on both sides. -/
theorem span_entrances (lines : LocalLines G) {A B : N} {L R L' R' : Word T}
    (sp : Spans h A B L R L' R') (pKind : Kind (HG ev base A) (KG ev base A))
    (cKind : Kind (HG ev base B) (KG ev base B)) :
    Enters move (modeOf ev base B cKind).first (modeOf ev base A pKind).first (read ev L) ∧
    Enters move (modeOf ev base B cKind).second (modeOf ev base A pKind).second (read ev L') := by
  have cross := crossing (start := start) sp
  have up (x : G) (hx : (HG ev base B).mem x) : (HG ev base A).mem (conj (ι (read ev R)) x) :=
    cross.first_subgroup ev base hx
  have down (x : G) (hx : (KG ev base A).mem x) : (KG ev base B).mem (conj (read ev R) x) :=
    cross.middle_subgroup ev base hx
  cases pKind with
  | finiteValues xs bound =>
    cases cKind with
    | finiteValues => exact ⟨trivial,trivial⟩
    | finiteGaps _ _ big => exact False.elim (incompatible big xs bound _ up)
    | coordinates _ _ big _ _ => exact False.elim (incompatible big xs bound _ up)
  | finiteGaps => cases cKind <;> exact ⟨trivial,trivial⟩
  | coordinates a ca _ ka _ =>
    cases cKind with
    | finiteValues => exact ⟨trivial,trivial⟩
    | finiteGaps xs bound _ => exact False.elim (incompatible ka xs bound _ down)
    | coordinates b cb hb _ rank =>
      have aligned := parent_child_axes lines ca cb (read ev R) ka hb rank up down
      have key := same_block (a := a) (b := b) aligned
      have fb (x : G) : E b.val x ↔ E (model (blockOf a)).val (conj (ι (frame b)) x) := by
        rw [key]; exact frame_membership b x
      have coeff := frame_coefficient lines (model (blockOf a)).property (frame_membership a) fb
        (parent_child_commensurators aligned)
      have component := ca.components _ (actual_h ev base (cross.trees _ _ (base.tree B)))
      have gap := cb.gaps _ ((Generated.of (cross.base_gap ev base)))
      have entry := child_entrances (fun x => (frame_membership a x).mp) (fun x => (fb x).mp) coeff
        (uA := U ev base A) (uB := U ev base B) (tA := T₀ ev base A) (tB := T₀ ev base B)
        (L := read ev L) (L' := read ev L')
        (by simpa [firstDiff, U, GroupLaw.assoc] using component)
        (by simpa [gapDiff, T₀, GroupLaw.assoc] using gap)
      exact ⟨tag_eq.mpr ⟨key,entry.1⟩, tag_eq.mpr ⟨key,entry.2⟩⟩

def gapList (A : N) (kind : Kind (HG ev base A) (KG ev base A)) : List G :=
  match kind with
  | .finiteGaps xs .. => xs.map fun q => q ⋆ T₀ ev base A
  | _ => []

def componentList (A : N) (kind : Kind (HG ev base A) (KG ev base A)) : List G :=
  match kind with
  | .finiteValues xs _ => xs.map (fun s => U ev base A ⋆ s) ++ xs.map (secondFrom ev base A)
  | _ => []

abbrev Kinds := ∀ A : N, Kind (HG ev base A) (KG ev base A)

def resources (kinds : Kinds ev base) (names : List N) (allNames : ∀ n, n ∈ names) (letters : List T) :
    TreeAdjoiningLanguages.HeadResources.Input N G where
  names := names
  allNames := allNames
  one := 𝟙
  middle := actualMiddle (h := h) (start := start) ev
  smallGaps A := gapList ev base A (kinds A)
  result := output ev base
  finiteComponents A := componentList ev base A (kinds A)
  terminals := 𝟙 :: letters.map ev

theorem finite_middle {A : N} (kind : Kind (HG ev base A) (KG ev base A))
    (small : modeOf ev base A kind = .finiteGaps) {t : G} (real : actualMiddle (h := h) (start := start) ev A t) :
    t ∈ gapList ev base A kind := by
  obtain ⟨p,w,s,ctx,rfl⟩ := real
  cases kind with
  | finiteValues | coordinates => contradiction
  | finiteGaps xs bound _ =>
    refine List.mem_map.mpr ⟨_, bound _ (actual_k ev base ctx), ?_⟩
    simp [gapDiff, GroupLaw.assoc]

theorem component_edges {A : N} {u v : Word T} (tree : Head h A u v) (sound : RootSound ev h start)
    (kind : Kind (HG ev base A) (KG ev base A)) (atoms : List G)
    (known : ∀ c ∈ componentList ev base A kind, c ∈ atoms) :
    ValueAt atoms move (modeOf ev base A kind).first (read ev u) ∧
    ValueAt atoms move (modeOf ev base A kind).second (read ev v) := by
  have hs := actual_h ev base tree
  have second := actual_second ev base sound tree
  cases kind with
  | finiteGaps => exact ⟨trivial,trivial⟩
  | finiteValues xs bound =>
    have chosen := bound _ hs
    refine ⟨known _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, chosen, ?_⟩)),
      known _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, chosen, second.symm⟩))⟩
    simp [firstDiff]
  | coordinates a ca _ _ _ =>
    have inE := ca.components _ hs
    have first := (frame_membership a _).mp inE
    have inv := (commensurator a.val).inv inE
    have back := (frame_membership a _).mp inv
    constructor
    · apply tag_eq.mpr; refine ⟨rfl,?_⟩
      simpa [CosetEq, conj, firstDiff, GroupLaw.assoc] using first
    · apply tag_eq.mpr; refine ⟨rfl,?_⟩
      simp only [second]
      simpa [CosetEq, conj, secondFrom, GroupLaw.assoc] using back

theorem gap_edge {A : N} (kind : Kind (HG ev base A) (KG ev base A)) {p q r s : State G}
    (mode : modeOf ev base A kind = .coordinates p q r s)
    {t : G} (real : actualMiddle (h := h) (start := start) ev A t) : move q t = r := by
  obtain ⟨preWord,midWord,postWord,ctx,rfl⟩ := real
  cases kind with
  | finiteValues | finiteGaps => contradiction
  | coordinates a ca _ _ _ =>
    cases mode
    apply tag_eq.mpr; refine ⟨rfl,?_⟩
    have mem := (frame_membership a _).mp (ca.gaps _ (actual_k ev base ctx))
    simpa [CosetEq, conj, gapDiff, GroupLaw.assoc] using mem



abbrev globalAction := TreeAdjoiningLanguages.CosetAtlas.action (evaluation ev) rfl rfl

theorem frame_facts (lines : LocalLines G) (sound : RootSound ev h start)
    (kinds : Kinds ev base) (names : List N) (allN : ∀ n, n ∈ names) (letters : List T) (allT : ∀ t, t ∈ letters) :
    Facts (evaluation ev) h (globalAction ev) (resources ev base kinds names allN letters)
      (fun A => modeOf ev base A (kinds A)) := by
  let d := resources ev base kinds names allN letters
  have terminal (a : Option T) : read ev a.toList ∈ d.terminals := by
    cases a with
    | none => exact List.mem_cons_self ..
    | some t =>
      change ev t ⋆ 𝟙 ∈ 𝟙 :: letters.map ev
      rw [GroupLaw.mul_one]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,allT t,rfl⟩)
  refine { sameOne := rfl, terminalValues := fun {_ a b} _ => ⟨terminal a,terminal b⟩,
           evaluation := ?_, components := ?_, enterChild := ?_, middleEdge := ?_, small := ?_,
           leftMiddle := ?_, rightMiddle := ?_, wrapMiddle := ?_ }
  · rintro A u v t tree ⟨p,w,s,ctx,rfl⟩
    simpa [evaluation, resources, output, GroupLaw.assoc] using sandwich ev base sound ctx tree
  · intro A u v tree
    exact component_edges ev base tree sound _ _ (fun _ mem => TreeAdjoiningLanguages.HeadResources.component_known d mem)
  · intro A B L R L' R' sp
    exact span_entrances ev base lines sp _ _
  · intro A p q r s t mode real
    exact gap_edge ev base (kinds A) mode real
  · intro A mode t real
    exact finite_middle ev base (kinds A) mode real
  · intro A B C rule
    refine ⟨⟨_,[],_,Context.leftB (base.ctx A) rule (base.tree C),rfl⟩,?_⟩
    rintro t ⟨p,w,s,ctx,rfl⟩
    exact ⟨_,w,_,Context.leftC ctx rule (base.tree B),rfl⟩
  · intro A B C rule
    refine ⟨⟨_,[],_,Context.rightC (base.ctx A) rule (base.tree B),rfl⟩,?_⟩
    rintro t ⟨p,w,s,ctx,rfl⟩
    exact ⟨_,w,_,Context.rightB ctx rule (base.tree C),rfl⟩
  · rintro A B C rule t ⟨p,w,s,ctx,rfl⟩
    refine ⟨⟨_,w,_,Context.wrapC ctx rule (base.tree B),rfl⟩,
      ⟨_,_,_,Context.wrapB ctx rule (base.tree C),?_⟩⟩
    simp [resources, output, U,V, GroupLaw.assoc]

theorem root_requested (kinds : Kinds ev base) (names : List N) (allN : ∀ n, n ∈ names) (letters : List T) :
    𝟙 ∈ TreeAdjoiningLanguages.HeadResources.requests (resources ev base kinds names allN letters) start :=
  TreeAdjoiningLanguages.HeadResources.one_requested _ ⟨[],[],[],Context.root,rfl⟩

theorem root_result (sound : RootSound ev h start) : output ev base start 𝟙 = 𝟙 := by
  simpa [output,U,V] using sound _ _ (base.tree start)

end TreeAdjoiningLanguages.HeadFrames
