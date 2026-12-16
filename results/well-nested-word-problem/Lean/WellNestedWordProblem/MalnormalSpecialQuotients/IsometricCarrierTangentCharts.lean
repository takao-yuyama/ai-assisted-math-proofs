import WellNestedWordProblem.MalnormalSpecialQuotients.DirectedCarrierTangents
import WellNestedWordProblem.MalnormalSpecialQuotients.NativeOrientedWallFamily

/-! Isometric carrier charts transport native wall cuts and their
orientations. Coorientation is preserved by each deck action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
attribute [local instance] deckWallAction
noncomputable section

variable {L M U V : Type} [Fintype L] [Fintype M] [Finite U] [Finite V]
variable {E : L → L → Prop} {F : M → M → Prop}
variable {X : Local E U} {Y : Local F V} {o : U} {p : V}
variable {S : Set (sites X o)} {T : Set (sites Y p)}

def tangentPhysicalWall (d : CarrierTangent X o S) : PhysicalWall E := d.2.val.physicalWall

def tangentCoorientedSign (d : CarrierTangent X o S) (x : S) : Bool :=
  coorientedNativeSign (tangentPhysicalWall d) x.val.val

omit [Fintype L] [Finite U] in
theorem tangent_initial_is_negative (ir : ∀ a, ¬E a a) (d : CarrierTangent X o S) :
    tangentCoorientedSign d (tangentInitial X o d) = false := by
  obtain ⟨a,e⟩ := d
  change Bool.xor (physicalSide E a e.val.physicalWall.2 e.val.initial.val)
    (physicalSide E a e.val.physicalWall.2 e.val.physicalWall.2.out) = false
  have same := physical_side_constant_on_link_coset E a e.val.physicalWall.2 (ir a)
    (Quotient.out_eq e.val.physicalWall.2).symm
  rw [same]
  cases physicalSide E a e.val.physicalWall.2 e.val.physicalWall.2.out <;> rfl

theorem tangent_terminal_is_positive (ir : ∀ a, ¬E a a) (d : CarrierTangent X o S) :
    tangentCoorientedSign d (tangentTerminal X o d) = true := by
  have apart : tangentCoorientedSign d (tangentInitial X o d) ≠
      tangentCoorientedSign d (tangentTerminal X o d) := by
    apply (cooriented_native_separation _ _ _).mpr
    have read := developed_artin_edge_crosses_its_wall (⟨d.1,d.2.val⟩ : ArtinDevelopedEdge X o)
    exact (congrArg (fun s : Set (PhysicalWall E) => tangentPhysicalWall d ∈ s) read).mpr rfl
  rw [tangent_initial_is_negative ir d] at apart
  cases h : tangentCoorientedSign d (tangentTerminal X o d)
  · exact (apart h.symm).elim
  · rfl

theorem tangent_read_is_farther_from_initial (ir : ∀ a, ¬E a a) (d : CarrierTangent X o S) (x : S) :
    tangentCoorientedSign d x = false ↔
      (metric X o).d x.val (tangentInitial X o d).val <
        (metric X o).d x.val (tangentTerminal X o d).val := by
  rw [←tangent_initial_is_negative ir d]
  have same := not_congr (cooriented_native_separation (tangentPhysicalWall d) x.val.val d.2.val.initial.val)
  simp only [not_not] at same
  exact same.trans (developed_artin_wall_side_is_closer_side ir ⟨d.1,d.2.val⟩ x.val)

omit [Fintype L] [Finite U] in
theorem wall_of_equal_crossing_on_tangent (d : CarrierTangent X o S) (w : PhysicalWall E)
    (read : coorientedNativeSign w (tangentInitial X o d).val.val ≠
      coorientedNativeSign w (tangentTerminal X o d).val.val) : w = tangentPhysicalWall d := by
  have hit : w ∈ physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.2.val.initial d.2.val.terminal :=
    (cooriented_native_separation _ _ _).mp read
  rw [developed_artin_edge_crosses_its_wall (⟨d.1,d.2.val⟩ : ArtinDevelopedEdge X o)] at hit
  exact Set.mem_singleton_iff.mp hit

variable (chart : S ≃ T)
variable (iso : ∀ x y : S, (metric Y p).d (chart x).val (chart y).val = (metric X o).d x.val y.val)

include iso in
def orderedEdgeChart : OrderedCarrierEdge X o S ≃ OrderedCarrierEdge Y p T where
  toFun e := ⟨⟨chart e.val.1,chart e.val.2⟩,(iso _ _).trans e.property⟩
  invFun e := ⟨⟨chart.symm e.val.1,chart.symm e.val.2⟩, by
    rw [←iso,chart.apply_symm_apply,chart.apply_symm_apply]
    exact e.property⟩
  left_inv e := Subtype.ext (Prod.ext (chart.symm_apply_apply _) (chart.symm_apply_apply _))
  right_inv e := Subtype.ext (Prod.ext (chart.apply_symm_apply _) (chart.apply_symm_apply _))

variable (ir : ∀ a, ¬E a a) (jr : ∀ a, ¬F a a)

def signedTangentChart : CarrierTangent X o S × Bool ≃ CarrierTangent Y p T × Bool :=
  (tangentEquivOrderedCarrierEdge X o S ir).trans
    ((orderedEdgeChart chart iso).trans (tangentEquivOrderedCarrierEdge Y p T jr).symm)

theorem signed_tangent_chart_endpoints (d : CarrierTangent X o S × Bool) :
    let e := signedTangentChart chart iso ir jr d
    chart (tangentStart X o S d) = tangentStart Y p T e ∧
      chart (tangentEnd X o S d) = tangentEnd Y p T e := by
  dsimp only
  have eq := (tangentEquivOrderedCarrierEdge Y p T jr).apply_symm_apply
    (orderedEdgeChart chart iso (tangentEquivOrderedCarrierEdge X o S ir d))
  exact ⟨(congrArg (fun k : OrderedCarrierEdge Y p T => k.val.1) eq).symm,
    (congrArg (fun k : OrderedCarrierEdge Y p T => k.val.2) eq).symm⟩

def unorderedTangent (d : CarrierTangent X o S) : CarrierTangent Y p T :=
  (signedTangentChart chart iso ir jr (d,true)).1

def chartDirection (d : CarrierTangent X o S) : Bool :=
  (signedTangentChart chart iso ir jr (d,true)).2

theorem signed_tangent_chart_is_surjective :
    Function.Surjective (unorderedTangent chart iso ir jr) := by
  intro d
  let f := signedTangentChart chart iso ir jr
  obtain ⟨⟨e,s⟩,read⟩ := f.surjective (d,true)
  cases s
  · have reverse : f (e,true) = (d,false) := by
      let q := tangentEquivOrderedCarrierEdge Y p T jr
      apply q.injective
      obtain ⟨start,last⟩ := signed_tangent_chart_endpoints chart iso ir jr (e,true)
      obtain ⟨first,finish⟩ := signed_tangent_chart_endpoints chart iso ir jr (e,false)
      change chart (tangentTerminal X o e) = tangentStart Y p T (f (e,false)) at first
      change chart (tangentInitial X o e) = tangentEnd Y p T (f (e,false)) at finish
      rw [read] at first finish
      exact Subtype.ext (Prod.ext (start.symm.trans finish) (last.symm.trans first))
    exact ⟨e,congrArg Prod.fst reverse⟩
  · exact ⟨e,congrArg Prod.fst read⟩

private theorem tangent_chart_cooriented_read (d : CarrierTangent X o S) (x : S) :
    tangentCoorientedSign d x =
      if chartDirection chart iso ir jr d then tangentCoorientedSign (unorderedTangent chart iso ir jr d) (chart x)
      else !(tangentCoorientedSign (unorderedTangent chart iso ir jr d) (chart x)) := by
  let e := unorderedTangent chart iso ir jr d
  let bit := chartDirection chart iso ir jr d
  obtain ⟨start,last⟩ := signed_tangent_chart_endpoints chart iso ir jr (d,true)
  change chart (tangentInitial X o d) = (if bit then tangentInitial Y p e else tangentTerminal Y p e) at start
  change chart (tangentTerminal X o d) = (if bit then tangentTerminal Y p e else tangentInitial Y p e) at last
  have read := tangent_read_is_farther_from_initial ir d x
  rw [←iso,←iso,start,last] at read
  by_cases b : bit = true
  · have same := read.trans (by simpa only [b,ite_true] using (tangent_read_is_farther_from_initial jr e (chart x)).symm)
    have sign : tangentCoorientedSign d x = tangentCoorientedSign e (chart x) := by
      cases a : tangentCoorientedSign d x <;> cases c : tangentCoorientedSign e (chart x) <;> simp_all
    change tangentCoorientedSign d x =
      if bit then tangentCoorientedSign e (chart x) else !(tangentCoorientedSign e (chart x))
    simpa only [b, ite_true] using sign
  · have eq : bit = false := Bool.eq_false_of_not_eq_true b
    simp only [eq,Bool.false_eq_true,ite_false] at read
    have rev : tangentCoorientedSign e (chart x) = true ↔
        (metric Y p).d (chart x).val (tangentTerminal Y p e).val <
          (metric Y p).d (chart x).val (tangentInitial Y p e).val := by
      have separated := developed_artin_edge_crosses_its_wall (⟨e.1,e.2.val⟩ : ArtinDevelopedEdge Y p)
      have sign := closer_to_same_side_at_wall_edge
        (developedArtinSign (X:=Y) (o:=p))
        (fun u v=>finitely_many_native_artin_separators u.val v.val)
        (developed_artin_metric_is_separator_count jr)
        (show physicalSeparators (developedArtinSign (X:=Y) (o:=p)) e.2.val.terminal e.2.val.initial =
          {e.2.val.physicalWall} by
            rw [←separated]
            ext w
            exact ne_comm) (chart x).val
      rw [←tangent_terminal_is_positive jr e]
      have same := not_congr (cooriented_native_separation (tangentPhysicalWall e) (chart x).val.val e.2.val.terminal.val)
      simp only [not_not] at same
      exact same.trans sign
    change tangentCoorientedSign d x = if bit then tangentCoorientedSign e (chart x) else _
    simp only [eq,Bool.false_eq_true,ite_false]
    have same := read.trans rev.symm
    cases a : tangentCoorientedSign d x <;> cases c : tangentCoorientedSign e (chart x) <;> simp_all


private theorem flips_same_sides (b x y : Bool) :
    ((if b then x else !x) ≠ (if b then y else !y)) ↔ x ≠ y := by
  cases b <;> cases x <;> cases y <;> decide

private theorem direction_of_equal_read (b c s : Bool)
    (h : (if b then s else !s) = (if c then s else !s)) : b = c := by
  cases b <;> cases c <;> cases s <;> simp_all

theorem tangent_chart_separation (d : CarrierTangent X o S) (x y : S) :
    (tangentCoorientedSign d x ≠ tangentCoorientedSign d y) ↔
      tangentCoorientedSign (unorderedTangent chart iso ir jr d) (chart x) ≠
        tangentCoorientedSign (unorderedTangent chart iso ir jr d) (chart y) := by
  rw [tangent_chart_cooriented_read chart iso ir jr d x, tangent_chart_cooriented_read chart iso ir jr d y]
  exact flips_same_sides _ _ _

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTIsometricCarrierTangentCharts : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTIsometricCarrierTangentCharts_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p

include ir in
private theorem tangent_wall_translate_iff (g : loops X o)
    (f : S → S) (onto : Function.Surjective f) (moves : ∀ x : S, (f x).val = g • x.val)
    (d e : CarrierTangent X o S) :
    g • tangentPhysicalWall d = tangentPhysicalWall e ↔
      ∀ x y : S, (tangentCoorientedSign d x ≠ tangentCoorientedSign d y) ↔
        tangentCoorientedSign e (f x) ≠ tangentCoorientedSign e (f y) := by
  have transport (x : S) : coorientedNativeSign (g • tangentPhysicalWall d) (f x).val.val =
      tangentCoorientedSign d x := by
    rw [moves]
    exact cooriented_native_sign_translate ir g.val (tangentPhysicalWall d) x.val.val
  constructor
  · intro h x y
    rw [h] at transport
    rw [←transport x,←transport y]
    rfl
  · intro h
    obtain ⟨x,atStart⟩ := onto (tangentInitial X o e)
    obtain ⟨y,atEnd⟩ := onto (tangentTerminal X o e)
    have apart : tangentCoorientedSign e (f x) ≠ tangentCoorientedSign e (f y) := by
      rw [atStart,atEnd,tangent_initial_is_negative ir e,tangent_terminal_is_positive ir e]
      decide
    apply wall_of_equal_crossing_on_tangent e
    rw [←atStart,←atEnd,transport,transport]
    exact (h x y).mpr apart

theorem tangent_chart_translates_physical_wall (g : loops X o) (h : loops Y p)
    (f : S → S) (onto : Function.Surjective f) (atX : ∀ x : S, (f x).val = g • x.val)
    (atY : ∀ x : S, (chart (f x)).val = h • (chart x).val)
    (d e : CarrierTangent X o S) :
    g • tangentPhysicalWall d = tangentPhysicalWall e ↔
      h • tangentPhysicalWall (unorderedTangent chart iso ir jr d) =
        tangentPhysicalWall (unorderedTangent chart iso ir jr e) := by
  let t := chart ∘ f ∘ chart.symm
  have onto' : Function.Surjective t := chart.surjective.comp (onto.comp chart.symm.surjective)
  have move (x : T) : (t x).val = h • x.val := by
    have hₓ := atY (chart.symm x)
    rwa [chart.apply_symm_apply] at hₓ
  rw [tangent_wall_translate_iff ir g f onto atX, tangent_wall_translate_iff jr h t onto' move]
  have read (x : S) : t (chart x) = chart (f x) := by simp [t]
  constructor
  · intro compare u v
    obtain ⟨x,rfl⟩ := chart.surjective u
    obtain ⟨y,rfl⟩ := chart.surjective v
    rw [read,read,←tangent_chart_separation chart iso ir jr,←tangent_chart_separation chart iso ir jr]
    exact compare x y
  · intro compare x y
    simpa only [read,←tangent_chart_separation chart iso ir jr] using compare (chart x) (chart y)

theorem tangent_chart_direction_is_invariant (g : loops X o) (h : loops Y p)
    (f : S → S) (onto : Function.Surjective f) (atX : ∀ x : S, (f x).val = g • x.val)
    (atY : ∀ x : S, (chart (f x)).val = h • (chart x).val)
    (d e : CarrierTangent X o S) (same : g • tangentPhysicalWall d = tangentPhysicalWall e) :
    chartDirection chart iso ir jr d = chartDirection chart iso ir jr e := by
  have other := (tangent_chart_translates_physical_wall chart iso ir jr g h f onto atX atY d e).mp same
  let x := tangentInitial X o d
  have left : tangentCoorientedSign e (f x) = tangentCoorientedSign d x := by
    unfold tangentCoorientedSign
    rw [←same,atX]
    exact cooriented_native_sign_translate ir g.val (tangentPhysicalWall d) x.val.val
  have right : tangentCoorientedSign (unorderedTangent chart iso ir jr e) (chart (f x)) =
      tangentCoorientedSign (unorderedTangent chart iso ir jr d) (chart x) := by
    unfold tangentCoorientedSign
    rw [←other,atY]
    exact cooriented_native_sign_translate jr h.val _ (chart x).val.val
  have compare := (tangent_chart_cooriented_read chart iso ir jr d x).symm.trans
    (left.symm.trans (tangent_chart_cooriented_read chart iso ir jr e (f x)))
  rw [right] at compare
  exact direction_of_equal_read _ _ _ compare

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.signed_tangent_chart_is_surjective
