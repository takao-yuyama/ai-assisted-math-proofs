import WellNestedWordProblem.CubicalGeometry.AnchoredBoundaryPanels
import WellNestedWordProblem.CubicalGeometry.MatchedReferenceGerms

/-! The two banks of a reference have as many actual components
as there are sheets of its descending type at the ends of a
single crossing. The face equations give equal counts. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1500000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)

structure FilledColorCut {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1)) where
  geometry : FilledSquareGeometry disc K
  embed : CellsEmbedded seeds K
  edges : B.edge=(H).Adj
  radius : ℕ
  near : ∀ a b,(filledWallProximity disc K loops radius).Adj a b → label b∈N (label a)
  proper : ∀ x a b,b∈N a → paint x a≠paint x b
  higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e))
  matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
    Same N (k+1) (paint x) (paint y) (label (Wall e))
  totalHigher : ∀ (x : V×U) (e : E),Src e=x.1 →
    j<paint x (label (Wall e)) → ∃ s : U,P.liftedEdge x (Dst e,s)

def filledPanelAt {B : Graded V} {k : ℕ} {label : W→Z} {N : Z→Finset Z}
    {P : PartialChamberSheets B U} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (e : E) (s : U) (colour : paint (Src e,s) (label (Wall e))=j) :
    FilledColorPanel disc K loops P label paint j :=
  ⟨(e,(Src e,s)),rfl,fun t h=>by
    have eH : B.edge (Src e) (Dst e) := by
      rw [S.edges]
      exact filled_germ_is_adjacent disc K e
    have lt := S.higher (show P.liftedEdge (Src e,s) (Dst e,t) from ⟨eH,h⟩) e rfl rfl
    rw [colour] at lt
    exact lt_irrefl _ lt,colour⟩

theorem filled_boundary_reference_of_panel {B : Graded V} {k : ℕ} {label : W→Z} {N : Z→Finset Z}
    {P : PartialChamberSheets B U} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (p : FilledColorPanel disc K loops P label paint j) :
    filledBoundaryReference disc K loops P label N k paint j (colorBoundaryOfPanel disc K loops P label paint j p)=
      filledPanelReference disc K loops P label N k paint j p := by
  let a := colorBoundaryOfPanel disc K loops P label paint j p
  exact filled_panel_reference_eq_of_component disc K loops P label N k paint j S.geometry S.embed S.edges
    S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) a.property.choose p
      (Subtype.ext a.property.choose_spec)

theorem filled_panel_references_at_same_germ {B : Graded V} {k : ℕ} {label : W→Z} {N : Z→Finset Z}
    {P : PartialChamberSheets B U} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (p q : FilledColorPanel disc K loops P label paint j) (face : p.val.1=q.val.1)
    (same : Same N (k+1) (paint p.val.2) (paint q.val.2) (label (Wall p.val.1))) :
    filledPanelReference disc K loops P label N k paint j p=
      filledPanelReference disc K loops P label N k paint j q := by
  have start : p.val.2.1=q.val.2.1 := p.property.1.symm.trans ((congrArg Src face).trans q.property.1)
  have form (a : FilledColorPanel disc K loops P label paint j) :
      filledPanelReference disc K loops P label N k paint j a=
      filledReferenceGerms disc K loops label N (k+1) (k+1) a.val.1
        (developedBankInSheet disc K loops P a.val.1 a.val.2) (paint a.val.2) :=
    congrArg (fun (A : Set V)=>filledReferenceGerms disc K loops label N (k+1) (k+1) a.val.1 A (paint a.val.2))
      (filled_color_boundary_support_eq disc K loops P label paint j S.geometry S.embed S.edges a)
  rw [form p,form q,←face]
  exact filled_reference_germs_eq_at_same_bank disc K loops S.geometry S.embed P S.edges
    S.radius k label N S.near paint j S.proper (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) S.totalHigher
    start (filled_color_panel_missing disc K loops P label paint j p)
    (face.symm ▸ filled_color_panel_missing disc K loops P label paint j q) p.property.2.2 same

theorem filled_panel_references_at_opposite_germs {B : Graded V} {k : ℕ} {label : W→Z} {N : Z→Finset Z}
    {P : PartialChamberSheets B U} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (p q : FilledColorPanel disc K loops P label paint j) (face : Rev p.val.1=q.val.1)
    (same : Same N (k+1) (paint p.val.2) (paint q.val.2) (label (Wall p.val.1))) :
    filledPanelReference disc K loops P label N k paint j p=
      filledPanelReference disc K loops P label N k paint j q := by
  have target : Dst p.val.1=q.val.2.1 :=
    (filled_germ_reverse_source disc K p.val.1).symm.trans ((congrArg Src face).trans q.property.1)
  have form (a : FilledColorPanel disc K loops P label paint j) :
      filledPanelReference disc K loops P label N k paint j a=
      filledReferenceGerms disc K loops label N (k+1) (k+1) a.val.1
        (developedBankInSheet disc K loops P a.val.1 a.val.2) (paint a.val.2) :=
    congrArg (fun (A : Set V)=>filledReferenceGerms disc K loops label N (k+1) (k+1) a.val.1 A (paint a.val.2))
      (filled_color_boundary_support_eq disc K loops P label paint j S.geometry S.embed S.edges a)
  rw [form p,form q,←face]
  exact filled_reference_germs_eq_at_opposite_face disc K loops S.geometry S.embed P S.edges
    S.radius k label N S.near paint j S.proper (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) S.totalHigher
    p.property.1 target (filled_color_panel_missing disc K loops P label paint j p)
    (face.symm ▸ filled_color_panel_missing disc K loops P label paint j q) p.property.2.2 same

def filledReferenceSideEquiv {B : Graded V} {k : ℕ} {label : W→Z} {N : Z→Finset Z}
    {P : PartialChamberSheets B U} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (p : FilledColorPanel disc K loops P label paint j) :
    {s : U // wallType N (k+1) (label (Wall p.val.1)) (paint (Src p.val.1,s))=
        wallType N (k+1) (label (Wall p.val.1)) (paint p.val.2)} ≃
    {b : FilledColorBoundary disc K loops P label paint j //
      filledBoundaryReference disc K loops P label N k paint j b=filledPanelReference disc K loops P label N k paint j p
      ∧ b.val.2=Oriented p.val.1} := by
  let e := p.val.1
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let cref := filledBoundaryReference disc K loops P label N k paint j
  let pref := filledPanelReference disc K loops P label N k paint j
  let L := {s : U // wallType N (k+1) (label (Wall e)) (paint (Src e,s))=
        wallType N (k+1) (label (Wall e)) (paint p.val.2)}
  let F := {b : FilledColorBoundary disc K loops P label paint j // cref b=pref p ∧ b.val.2=Oriented e}
  have typed (s : L) : Same N (k+1) (paint (Src e,s.val)) (paint p.val.2) (label (Wall e)) :=
    (same_iff N (k+1) (label (Wall e)) _ _).mp s.property
  let q (s : L) := filledPanelAt disc K loops S e s.val (((typed s).color N).trans p.property.2.2)
  let f (s : L) : F := ⟨key (q s),
    (filled_boundary_reference_of_panel disc K loops S (q s)).trans
      (filled_panel_references_at_same_germ disc K loops S (q s) p rfl (typed s)),rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro s t eq
    have a : (Src e,s.val)∈(key (q s)).val.1 := ReflTransGen.refl
    have b : (Src e,t.val)∈(key (q t)).val.1 := ReflTransGen.refl
    have ab : key (q s)=key (q t) := congrArg (fun z : F=>z.val) eq
    have b' : (Src e,t.val)∈(key (q s)).val.1 := ab.symm ▸ b
    apply Subtype.ext
    exact congrArg Prod.snd (filled_boundary_chamber_site_unique disc K loops P label paint j
      S.geometry S.embed S.edges (key (q s)) a b' rfl)
  · intro b
    have has : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) e (paint p.val.2)∈
        cref b.val := by
      rw [show cref b.val=pref p from b.property.1]
      exact (filled_panel_reference_contains_germ disc K loops P label N paint j p).1
    obtain ⟨a,atE,atB,same⟩ := filled_boundary_has_anchored_panel disc K loops P label N k paint j
      S.geometry S.embed S.edges S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched)
      b.val e (paint p.val.2) has b.property.2
    have x : Src e=a.val.2.1 := (congrArg Src atE).symm.trans a.property.1
    have site : (Src e,a.val.2.2)=a.val.2 := Prod.ext x rfl
    let s : L := ⟨a.val.2.2,by
      rw [site]
      exact ((same_iff N (k+1) (label (Wall e)) _ _).mpr same).symm⟩
    refine ⟨s,Subtype.ext ?_⟩
    have panel : q s=a := Subtype.ext (Prod.ext atE.symm site)
    change key (q s)=b.val
    rw [panel]
    exact atB

def FilledFaceCounts (label : W→Z) (N : Z→Finset Z) (depth n : ℕ)
    (paint : (V×U)→Z→Fin n) : Prop :=
  ∀ e : E,∀ t : WallType N depth (label (Wall e)) n,
    Nat.card {s : U // wallType N depth (label (Wall e)) (paint (Src e,s))=t} =
      Nat.card {s : U // wallType N depth (label (Wall e)) (paint (Dst e,s))=t}

theorem filled_face_counts_full_type (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (balance : FilledFaceCounts disc K loops label N k (k+1) paint) :
    FilledFaceCounts disc K loops label N (k+1) (k+1) paint := by
  intro e t
  obtain ⟨c,rfl⟩ := Quotient.mk_surjective t
  let z := label (Wall e)
  have fibre (v : V) :
      {s : U // wallType N (k+1) z (paint (v,s))=wallType N (k+1) z c} ≃
      {s : U // wallType N k z (paint (v,s))=wallType N k z c} :=
    Equiv.subtypeEquiv (Equiv.refl U) (fun s=>
      (same_iff N (k+1) z _ _).trans
        (((CubicalGeometry.WallColoring.same_stabilizes_at_color_rank N k _ _ z (Nat.le_of_lt_succ (paint (v,s) z).isLt)).symm).trans
          ((same_iff N k z _ _).symm)))
  exact (Nat.card_congr (fibre (Src e))).trans
    ((balance e (wallType N k z c)).trans (Nat.card_congr (fibre (Dst e))).symm)

theorem filled_reference_two_sides_balanced [Finite U] {B : Graded V} {k : ℕ}
    {label : W→Z} {N : Z→Finset Z} {P : PartialChamberSheets B U}
    {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (balance : FilledFaceCounts disc K loops label N (k+1) (k+1) paint)
    (p : FilledColorPanel disc K loops P label paint j) :
    Nat.card {b : FilledColorBoundary disc K loops P label paint j //
      filledBoundaryReference disc K loops P label N k paint j b=filledPanelReference disc K loops P label N k paint j p
      ∧ b.val.2=Oriented p.val.1} =
    Nat.card {b : FilledColorBoundary disc K loops P label paint j //
      filledBoundaryReference disc K loops P label N k paint j b=filledPanelReference disc K loops P label N k paint j p
      ∧ b.val.2=Oriented (Rev p.val.1)} := by
  let e := p.val.1
  let z := label (Wall e)
  let t := wallType N (k+1) z (paint p.val.2)
  let L := {s : U // wallType N (k+1) z (paint (Src e,s))=t}
  let R := {s : U // wallType N (k+1) z (paint (Dst e,s))=t}
  have cards : Nat.card L=Nat.card R := balance e t
  have inhabited : Nonempty L := ⟨⟨p.val.2.2,by
    have eq : (Src e,p.val.2.2)=p.val.2 := Prod.ext p.property.1 rfl
    change wallType N (k+1) z (paint (Src e,p.val.2.2))=wallType N (k+1) z (paint p.val.2)
    rw [eq]⟩⟩
  obtain ⟨s⟩ : Nonempty R := Finite.card_pos_iff.mp (cards ▸ Finite.card_pos_iff.mpr inhabited)
  have revSource : Src (Rev e)=Dst e := filled_germ_reverse_source disc K e
  have revLabel : label (Wall (Rev e))=z := congrArg label (filled_wall_of_reverse_germ disc K loops e)
  have same : Same N (k+1) (paint (Src (Rev e),s.val)) (paint p.val.2) z := by
    rw [revSource]
    exact (same_iff N (k+1) z _ _).mp s.property
  have colour : paint (Src (Rev e),s.val) (label (Wall (Rev e)))=j := by
    rw [revLabel,same.color N]
    exact p.property.2.2
  let q := filledPanelAt disc K loops S (Rev e) s.val colour
  have ref := filled_panel_references_at_opposite_germs disc K loops S p q rfl
    ((same_equivalence N (k+1) z).symm same)
  let Q := {u : U // wallType N (k+1) (label (Wall q.val.1)) (paint (Src q.val.1,u))=
      wallType N (k+1) (label (Wall q.val.1)) (paint q.val.2)}
  have toR : Q≃R := Equiv.subtypeEquiv (Equiv.refl U) (fun u=>by
    change (wallType N (k+1) (label (Wall (Rev e))) (paint (Src (Rev e),u))=
      wallType N (k+1) (label (Wall (Rev e))) (paint (Src (Rev e),s.val))) ↔
      wallType N (k+1) z (paint (Dst e,u))=t
    rw [revSource,revLabel]
    rw [s.property])
  have qc := Nat.card_congr (filledReferenceSideEquiv disc K loops S q)
  have pc := Nat.card_congr (filledReferenceSideEquiv disc K loops S p)
  rw [←ref] at qc
  exact pc.symm.trans (cards.trans ((Nat.card_congr toR).symm.trans qc))

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filledReferenceSideEquiv
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_two_sides_balanced
