import WellNestedWordProblem.RelativeSurfaceMaps.EdgeBlockCodes
import WellNestedWordProblem.RelativeSurfaceMaps.PortDartMatching
import WNGraphPairStarGluing

/-! The gluing equations for vertex blocks and their matching on occupied ports. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E}

abbrev PositiveEdgeBlock (w : Multiword I E) :=
  {k : EdgeBlockCode w // k.direction.2 = true}

namespace PositiveEdgeBlock

/-- The code read at the indicated end of a positively oriented edge. -/
def side (k : PositiveEdgeBlock w) (b : Bool) : EdgeBlockCode w :=
  if b then k.val else k.val.reverse

@[simp] theorem side_true (k : PositiveEdgeBlock w) : k.side true = k.val := rfl
@[simp] theorem side_false (k : PositiveEdgeBlock w) : k.side false = k.val.reverse := rfl

@[simp] theorem side_direction_sign (k : PositiveEdgeBlock w) (b : Bool) :
    (k.side b).direction.2 = b := by
  cases b with
  | false => change (!k.val.direction.2) = false; rw [k.property]; rfl
  | true => exact k.property

/-- Normalise a port's code to its positively oriented end. -/
def ofSide (c : EdgeBlockCode w) (b : Bool) (sign : c.direction.2 = b) :
    PositiveEdgeBlock w :=
  if eq : b = true then ⟨c,sign.trans eq⟩ else
    ⟨c.reverse,by
      have neg : b = false := by cases b <;> simp_all
      change (!c.direction.2) = true
      rw [sign,neg]
      rfl⟩

@[simp] theorem ofSide_side (c : EdgeBlockCode w) (b : Bool) (sign : c.direction.2 = b) :
    (ofSide c b sign).side b = c := by cases b <;> simp [ofSide]

@[simp] theorem side_ofSide (k : PositiveEdgeBlock w) (b : Bool) :
    ofSide (k.side b) b (k.side_direction_sign b) = k := by
  apply Subtype.ext
  cases b <;> simp [ofSide]

theorem side_injective (b : Bool) : Function.Injective (fun k : PositiveEdgeBlock w => k.side b) := by
  intro k l eq
  cases b
  · exact Subtype.ext (by simpa using congrArg EdgeBlockCode.reverse eq)
  · exact Subtype.ext eq

end PositiveEdgeBlock

namespace VertexBlock

/-- An occupied port contains a flag of the specified direction. -/
def HasPort (B : VertexBlock w) (g : Direction E) : Prop := Nonempty (B.PortFlags g)

theorem hasPort_of_dart (B : VertexBlock w) (d : B.Dart) : B.HasPort (B.label d) := by
  obtain ⟨f,_⟩ := B.flagOwner_surjective (B.label d) ⟨d,rfl⟩
  exact ⟨f⟩

/-- A copy of a block with an occupied port realising the specified end. -/
def AtPort (B : VertexBlock w) (c : EdgeBlockCode w) : Prop :=
  B.HasPort c.direction ∧ B.portCode c.direction = c

theorem atPort_code (B : VertexBlock w) (g : Direction E) (h : B.HasPort g) :
    B.AtPort (B.portCode g) := ⟨h,rfl⟩

theorem atPort_sig {B C : VertexBlock w} (same : B.signature = C.signature) (c : EdgeBlockCode w) :
    B.AtPort c ↔ C.AtPort c := by
  have eq : B.portCode c.direction = C.portCode c.direction :=
    congrArg (fun s => EdgeBlockCode.ofSignature (w := w) s c.direction) same
  have occupied : B.HasPort c.direction ↔ C.HasPort c.direction := by
    constructor
    · rintro ⟨f⟩
      have active := B.portFlag_active c.direction f
      rw [eq] at active
      exact ⟨C.portFlag c.direction f.val.val active⟩
    · rintro ⟨f⟩
      have active := C.portFlag_active c.direction f
      rw [← eq] at active
      exact ⟨B.portFlag c.direction f.val.val active⟩
  unfold AtPort
  rw [eq,occupied]

end VertexBlock

namespace BlockGluing

variable {S U : Type}

private noncomputable def indicator (p : Prop) : ℕ := open Classical in if p then 1 else 0

/-- The edge rows count ports and the boundary rows count occurrences of turns. -/
noncomputable def stars (B : S → VertexBlock w) :
    Stars S (PositiveEdgeBlock w) (Tag w) :=
  ⟨fun s k => indicator ((B s).AtPort (k.side true)),
   fun s k => indicator ((B s).AtPort (k.side false)),
   fun s t => indicator (t ∈ (B s).phases)⟩

abbrev Ports (B : U → VertexBlock w) (k : PositiveEdgeBlock w) (b : Bool) :=
  {u : U // (B u).AtPort (k.side b)}

structure Matching (B : U → VertexBlock w) where
  matchPort : ∀ k : PositiveEdgeBlock w, Ports B k true ≃ Ports B k false

namespace Matching

variable {B : U → VertexBlock w} (M : Matching B) (k : PositiveEdgeBlock w)

/-- A matched port of the negative end has exactly the reversed code. -/
def portMatch (p : Ports B k true) :
    (B p.val).PortMatch (B (M.matchPort k p).val) k.val.direction := by
  have outCode := p.property.2
  have inCode := (M.matchPort k p).property.2
  have eq : ((B p.val).portCode k.val.direction).reverse =
      (B (M.matchPort k p).val).portCode (opposite k.val.direction) :=
    (congrArg EdgeBlockCode.reverse outCode).trans inCode.symm
  exact VertexBlock.portMatchOfCodeEq eq

end Matching

section Counts

variable (B : S → VertexBlock w) (x : S → ℕ)

private noncomputable def indicatorIncidence (P : S → Prop) :
    Incidences x (fun s => indicator (P s)) ≃
      {u : Vertices x // P u.1} := by
  classical
  have present (s : S) (d : Fin (indicator (P s))) : P s := by
    by_contra h
    simpa [indicator,h] using d.isLt
  refine
    { toFun := fun h => ⟨origin h,present h.1 h.2.2⟩
      invFun := fun u => ⟨u.val.1,u.val.2,⟨0,by simp [indicator,u.property]⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨s,j,d⟩
    have limit : d.val < 1 := by simpa [indicator,present s d] using d.isLt
    cases d with
    | mk n h =>
      change n < 1 at limit
      have eq : n = 0 := by omega
      subst n
      rfl
  · rintro ⟨⟨s,j⟩,h⟩
    rfl

noncomputable def row (B : S → VertexBlock w) (k : PositiveEdgeBlock w) (b : Bool) : S → ℕ :=
  if b then fun s => (stars B).outgoing s k else fun s => (stars B).incoming s k

noncomputable def incidencePort (k : PositiveEdgeBlock w) (b : Bool) :
    Incidences x (row B k b) ≃ Ports (fun u : Vertices x => B u.1) k b := by
  cases b <;> exact indicatorIncidence x (fun s => (B s).AtPort (k.side _))

noncomputable def incidenceTurn (t : Tag w) :
    Incidences x (fun s => (stars B).turns s t) ≃
      {u : Vertices x // t ∈ (B u.1).phases} :=
  indicatorIncidence x (fun s => t ∈ (B s).phases)

noncomputable def Gluing.toMatching (g : WellNestedWordProblem.GraphPair.Gluing (stars B) x) :
    Matching (fun u : Vertices x => B u.1) where
  matchPort k := (incidencePort B x k true).symm.trans
    ((g.matchEdge k).trans (incidencePort B x k false))

noncomputable def Matching.toGluing (m : Matching (fun u : Vertices x => B u.1)) :
    WellNestedWordProblem.GraphPair.Gluing (stars B) x where
  matchEdge k := (incidencePort B x k true).trans
    ((m.matchPort k).trans (incidencePort B x k false).symm)

variable [Fintype S]

/-- The equations are exact for port matching and common degree at every marked turn. -/
theorem equations_iff_matching (base : Tag w) :
    x ∈ solutions (defect (stars B) base) ↔
      Nonempty (Matching (fun u : Vertices x => B u.1)) ∧
      ∀ t, Nat.card {u : Vertices x // t ∈ (B u.1).phases} =
        Nat.card {u : Vertices x // base ∈ (B u.1).phases} := by
  have card (t : Tag w) :
      Nat.card {u : Vertices x // t ∈ (B u.1).phases} =
        total (fun s => (stars B).turns s t) x := by
    rw [← Nat.card_congr (incidenceTurn B x t),Nat.card_eq_fintype_card,incidence_count]
  rw [equation_iff_gluable]
  simp only [card,incidence_count]
  exact and_congr
    ⟨fun ⟨g⟩ => ⟨Gluing.toMatching B x g⟩,fun ⟨m⟩ => ⟨Matching.toGluing B x m⟩⟩ Iff.rfl

end Counts
end BlockGluing
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.portMatch
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.equations_iff_matching
