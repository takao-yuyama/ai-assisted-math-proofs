import WellNestedWordProblem.RelativeSurfaceMaps.CorePhaseCensus
import WellNestedWordProblem.RelativeSurfaceMaps.MarkedCoreSupport
import WellNestedWordProblem.RelativeSurfaceMaps.FoldedPeripheralComparison

/-! The marked traces on the finite cores give physical Whitehead
pieces. The uniform degree is computed using their actual turns. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

noncomputable section

variable {I E : Type} {target : I → FreeGroup E} {word : I → Word E}
variable {S : FreePairFamily target} {M : (p : S.Parts) → CoreModel (S.map p).hom.range}
variable (P : (p : S.Parts) → PhaseTracks (S.map p) word (M p))

private abbrev unionSource {S : FreePairFamily target} (M : (p : S.Parts) → CoreModel (S.map p).hom.range)
    (e : (p : S.Parts) × (M p).E) : (p : S.Parts) × (M p).V := ⟨e.1,(M e.1).src e.2⟩
private abbrev unionTarget {S : FreePairFamily target} (M : (p : S.Parts) → CoreModel (S.map p).hom.range)
    (e : (p : S.Parts) × (M p).E) : (p : S.Parts) × (M p).V := ⟨e.1,(M e.1).dst e.2⟩

private theorem union_initial (p : S.Parts) (a : Lit (M p).E) :
    initialEnd (unionSource M) (unionTarget M) (⟨p,a.1⟩,a.2) = ⟨p, initialEnd (M p).src (M p).dst a⟩ := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

/-- Put together the actual cores without identifying any vertices,
edges or marked visits that came from different components. -/
def markedGraph (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬IsOfFinOrder (target i)) : PeripheralGraph word where
  V := Σ p, (M p).V
  E' := Σ p, (M p).E
  Visit := Σ p, (P p).Visit
  finiteV := inferInstance
  finiteE := inferInstance
  src := unionSource M
  dst := unionTarget M
  label := fun a => (M a.1).label a.2
  next := Equiv.sigmaCongrRight (fun p => (P p).next)
  dart := fun s => (⟨s.1,((P s.1).dart s.2).1⟩,((P s.1).dart s.2).2)
  phase := fun s => (P s.1).phase s.2
  step := by
    rintro ⟨p,s⟩
    let incoming := flip ((P p).dart s)
    let outgoing := (P p).dart ((P p).next s)
    change initialEnd (unionSource M) (unionTarget M) (⟨p,incoming.1⟩,incoming.2) =
      initialEnd (unionSource M) (unionTarget M) (⟨p,outgoing.1⟩,outgoing.2)
    calc
      _ = (⟨p,initialEnd (M p).src (M p).dst incoming⟩ : Σ q, (M q).V) :=
        union_initial p incoming
      _ = ⟨p,initialEnd (M p).src (M p).dst outgoing⟩ :=
        congrArg (fun v : (M p).V => (⟨p,v⟩ : Σ q, (M q).V)) ((P p).step s)
      _ = _ := (union_initial p outgoing).symm
  phase_next := fun s => (P s.1).phase_next s.2
  dart_label := fun s => (P s.1).dart_label s.2
  separated := by
    rintro ⟨p,s⟩ ⟨q,t⟩ site phase
    change initialEnd (unionSource M) (unionTarget M) (⟨p,((P p).dart s).1⟩,((P p).dart s).2) =
      initialEnd (unionSource M) (unionTarget M) (⟨q,((P q).dart t).1⟩,((P q).dart t).2) at site
    rw [union_initial, union_initial] at site
    have eq : p = q := congrArg Sigma.fst site
    subst q
    have hit : (P p).vertex s = (P p).vertex t := (Sigma.mk.inj_iff.mp site).2.eq
    exact congrArg (Sigma.mk p) ((P p).separated reads live hit phase)

variable (reads : ∀ i, FreeGroup.mk (word i) = target i)
variable (live : ∀ i, ¬IsOfFinOrder (target i))

theorem marked_vertex (s : (markedGraph P reads live).Visit) :
    (markedGraph P reads live).vertex s = ⟨s.1,(P s.1).vertex s.2⟩ := union_initial s.1 _

theorem marked_folded :
    Folded (markedGraph P reads live).src (markedGraph P reads live).dst (markedGraph P reads live).label := by
  constructor
  · rintro ⟨p,e⟩ ⟨q,f⟩ label site
    change (⟨p,(M p).src e⟩ : Σ p,(M p).V) = ⟨q,(M q).src f⟩ at site
    have eq : p = q := congrArg Sigma.fst site
    subst q
    exact congrArg (Sigma.mk p) ((M p).folded.outgoing e f label (Sigma.mk.inj_iff.mp site).2.eq)
  · rintro ⟨p,e⟩ ⟨q,f⟩ label site
    change (⟨p,(M p).dst e⟩ : Σ p,(M p).V) = ⟨q,(M q).dst f⟩ at site
    have eq : p = q := congrArg Sigma.fst site
    subst q
    exact congrArg (Sigma.mk p) ((M p).folded.incoming e f label (Sigma.mk.inj_iff.mp site).2.eq)

theorem marked_count [Fintype I] (t : Tag word) :
    Nat.card {v : (markedGraph P reads live).V // t ∈ (markedGraph P reads live).used v} = S.sheets := by
  let G := markedGraph P reads live
  let e : {v : G.V // t ∈ G.used v} ≃ S.Occupied P t :=
    Equiv.subtypeEquivRight (fun ⟨p,v⟩ => by
      let x : G.V := ⟨p,v⟩
      refine (G.mem_used (v := x) (t := t)).trans ?_
      constructor
      · rintro ⟨⟨q,s⟩,loc,read⟩
        have joined : (⟨q,(P q).vertex s⟩ : Σ p, (M p).V) = ⟨p,v⟩ :=
          (marked_vertex P reads live ⟨q,s⟩).symm.trans loc
        have eq : q = p := congrArg Sigma.fst joined
        subst q
        exact ⟨s,(Sigma.mk.inj_iff.mp joined).2.eq,read⟩
      · rintro ⟨s,loc,read⟩
        exact ⟨⟨p,s⟩,(marked_vertex P reads live _).trans (congrArg (Sigma.mk p) loc),read⟩)
  exact (Nat.card_congr e).trans (S.occupied_count P reads live t)

theorem marked_defect (χ : (∑ p, ((Nat.card (M p).E : ℤ) - Nat.card (M p).V)) = S.defect) :
    (Nat.card (markedGraph P reads live).E' : ℤ) - Nat.card (markedGraph P reads live).V = S.defect := by
  change (Nat.card (Σ p, (M p).E) : ℤ) - Nat.card (Σ p, (M p).V) = S.defect
  rw [Nat.card_sigma, Nat.card_sigma, ← χ, Finset.sum_sub_distrib]
  push_cast
  rfl

/-- The original family defect is the numerator in the maximality
comparison, provided that every edge is used and the physical
Whitehead pieces already satisfy the local conditions. -/
theorem compare_marked [Fintype I] [Fintype E] (maximum : FoldedMaximum word)
    (χ : (∑ p, ((Nat.card (M p).E : ℤ) - Nat.card (M p).V)) = S.defect)
    (uncut : ∀ v, ((markedGraph P reads live).localPiece v).Uncut)
    (used : ∀ v, ((markedGraph P reads live).used v).Nonempty)
    (traversed : ∀ a : (markedGraph P reads live).E', ∃ s, ((markedGraph P reads live).dart s).1 = a) :
    (S.defect : ℚ) / S.sheets ≤
      ((Nat.card ((system word).MiddleEdge maximum.count) : ℚ) - Nat.card (Vertices maximum.count)) /
        maximum.degree := by
  let G := markedGraph P reads live
  let e : G.ReadEdges ≃ G.E' :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun a => ⟨⟨a,traversed a⟩,rfl⟩⟩
  have bound := G.compare_folded maximum (marked_folded P reads live) uncut used S.sheets S.positive
    (marked_count P reads live)
  have χQ := congrArg (fun a : ℤ => (a : ℚ)) (marked_defect P reads live χ)
  rw [Nat.card_congr e] at bound
  simp only [Int.cast_sub, Int.cast_natCast] at χQ
  rw [χQ] at bound
  exact bound

theorem marked_traversed [DecidableEq E]
    (leafless : ∀ p v, 2 ≤ degree (M p).src (M p).dst v)
    (a : (markedGraph P reads live).E') :
    ∃ s, ((markedGraph P reads live).dart s).1 = a := by
  obtain ⟨p,e⟩ := a
  let _ := S.nontrivialAlphabet p
  obtain ⟨s,hit⟩ := (P p).every_edge_read reads (S.irreducible p) (leafless p) e
  exact ⟨⟨p,s⟩,congrArg (Sigma.mk p) hit⟩

theorem marked_nonempty [DecidableEq E] [Fintype I]
    (leafless : ∀ p v, 2 ≤ degree (M p).src (M p).dst v)
    (v : (markedGraph P reads live).V) :
    ((markedGraph P reads live).used v).Nonempty := by
  let G := markedGraph P reads live
  obtain ⟨p,v⟩ := v
  have card : 0 < Nat.card (Germ (M p).src (M p).dst v) :=
    lt_of_lt_of_le (by decide) (leafless p v)
  let _ := Fintype.ofFinite (Germ (M p).src (M p).dst v)
  have present : Nonempty (Germ (M p).src (M p).dst v) :=
    Fintype.card_pos_iff.mp (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨⟨⟨a,b⟩,at_⟩⟩ := present
  let e : G.ReadEdges := ⟨⟨p,a⟩,marked_traversed P reads live leafless ⟨p,a⟩⟩
  obtain ⟨f,site,_⟩ := (G.oriented e b).property
  refine ⟨G.phase f.1,G.mem_used.mpr ⟨f.1,site.trans ?_,rfl⟩⟩
  exact (union_initial p (a,b)).trans (congrArg (Sigma.mk p) at_)

/-- For the irreducible family only the local Whitehead condition
remains as an extra hypothesis of the folded comparison. -/
theorem compare_irreducible_cores [Fintype I] [Fintype E] [DecidableEq E] (maximum : FoldedMaximum word)
    (leafless : ∀ p v, 2 ≤ degree (M p).src (M p).dst v)
    (χ : (∑ p, ((Nat.card (M p).E : ℤ) - Nat.card (M p).V)) = S.defect)
    (uncut : ∀ v, ((markedGraph P reads live).localPiece v).Uncut) :
    (S.defect : ℚ) / S.sheets ≤
      ((Nat.card ((system word).MiddleEdge maximum.count) : ℚ) - Nat.card (Vertices maximum.count)) /
        maximum.degree :=
  compare_marked P reads live maximum χ uncut (marked_nonempty P reads live leafless)
    (marked_traversed P reads live leafless)

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.markedGraph
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.marked_count
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.marked_defect
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.compare_marked
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.compare_irreducible_cores
