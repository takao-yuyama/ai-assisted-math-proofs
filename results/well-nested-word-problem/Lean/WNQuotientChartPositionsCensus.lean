import WNQuotientChartPositionsTester
import WNQuotientChartPositionsCounting
import WNQuotientChartPositionsClips
import WNQuotientCensusLaw

/-! Derive all the measurements for independent row exchange from
one actual cut of the repeated tester. -/
namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.TouchedRows
  WellNestedWordProblem.Quotient.RepeatedRows WellNestedWordProblem.Quotient.RowOverlay WellNestedWordProblem.Quotient.GoodAddresses WellNestedWordProblem.Quotient.RowCensus
  WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.PhysicalOverlay
variable {U S N:Type} {Γ:Grammar (Tag U S) N}

theorem census (Γ:Grammar (Tag U S) N) : CensusLaw Γ := by
  classical
  intro I n l p M D k B word gate z _ width marks rank light snap
  let t := enclose snap.cut
  let inked := printed word z gate
  let Z := spots 0 inked
  let R (i:Fin n) := (equalRows n l i).sites
  let Q := addresses snap.cut
  let own (q:Q) := spots 0 (mask t q)
  let segs (q:Q) := intervals q 0 (tape [] t)
  let cells (q:Q) (i:Fin n) := own q∩Z∩R i
  have covered (q:Q) : (segs q).biUnion Span.sites=own q := by
    rw [show segs q=intervals q.val 0 (tape [] t) from rfl,cover,←letters_eq]; rfl
  have original : ((letters [] t).map Prod.snd) = WellNestedWordProblem.Quotient.Tester.packed (rows word (List.ofFn z)) gate := by
    rw [spell _ _ (sealed snap.cut)]
    change (output snap.cut.top).flatten=_
    rw [snap.written]; simp
  have flags : (letters [] t).map (fun x=>ink x.2)=inked := by
    simpa only [inked,printed,List.map_map,Function.comp_def] using congrArg (List.map ink) original
  have bound (q:Q) : n*l≤(mask t q).length := by
    have length := congrArg List.length flags
    simpa only [mask,letters,List.length_map] using (width_le word width z gate).trans_eq length.symm
  have measurements (q:Q) : (segs q).card≤3*k ∧ M≤(own q∩Z).card ∧ (own q∩Z).card≤D ∧
      ∀s d,Clustered (((mask t q).drop s).take d) (3*k) := by
    obtain ⟨v,inside,two,lo,hi,linear⟩ := WellNestedWordProblem.Quotient.GoodAddresses.select snap.valid q.val q.property
    have permitted := WellNestedWordProblem.Quotient.LiteralSlots.width rank (WellNestedWordProblem.Quotient.LinearPorts.budget_of_linear linear) two
    have linearAll : ∀u∈pieces t,WellNestedWordProblem.Quotient.LinearPorts.Linear u := snap.valid.portLinearity
    have mass := region_mass [] q.val ink v t (sealed _) linearAll inside
    rw [flags,show (fun a:Tag U S=>if ink a then 1 else 0)=marked from funext vote_ink] at mass
    change (own q∩Z).card=_ at mass
    have amount := (owned_slots [] q.val v t (sealed _) linearAll inside).length_eq
    simp only [allRuns,List.length_map,List.length_range] at amount
    refine ⟨(count_intervals q.val 0 (tape [] t)).trans (amount.le.trans permitted),mass.symm ▸ lo,mass.symm ▸ hi,?_⟩
    intro s d
    obtain ⟨pre,vv,len,sh⟩ := clustered q.val v t (sealed _) linearAll inside s d
    exact ⟨pre,vv,len.trans permitted,sh⟩
  have crop (bits:List Bool) (i:Fin n) : spots (i.val*l) (slice bits i.val l)=spots 0 bits∩R i := by
    simpa only [slice,R,equalRows,Nat.succ_mul] using restriction bits (i.val*l) l
  have zrow (i:Fin n) : Z∩R i=spots (i.val*l) ((word (z i)).map Prod.snd) := by
    rw [←crop,show slice inked i.val l = (word (z i)).map Prod.snd from bits_row word width z gate i]
  have cap (i:Fin n) : (Z∩R i).card=p := by
    rw [zrow,spots_card]; exact marks _
  have total (q:Q) : (∑i,(cells q i).card)=(own q∩Z).card := by
    rw [part_sum]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,cells,Finset.mem_inter]
      constructor
      · rintro ⟨i,h,_⟩; exact h
      · intro h
        obtain ⟨i,hi⟩ := bits_coverage word width z gate x h.2
        exact ⟨i,h,hi⟩
    · intro i j ne
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact ne (equal_disjoint n l i j x (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2)
  let touches (q:Q) := WellNestedWordProblem.Quotient.TouchedRows.near (equalRows n l) (segs q)
  have meeting (q:Q) (i:Fin n) : i∈touches q ↔ ∃x,x∈own q ∧ x∈R i := by
    rw [show touches q=WellNestedWordProblem.Quotient.TouchedRows.near (equalRows n l) (segs q) from rfl,near_iff,←covered]
    simp only [Finset.mem_biUnion]; constructor
    · rintro ⟨s,hs,x,hx,inrow⟩; exact ⟨x,⟨s,hs,hx⟩,inrow⟩
    · rintro ⟨x,⟨s,hs,hx⟩,inrow⟩; exact ⟨s,hs,x,hx,inrow⟩
  refine ⟨⟨touches,(fun q i=>(cells q i).card),?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro q
    apply marked_bound (equalRows n l) (equal_disjoint n l) (segs q) Z p D (3*k) light (measurements q).1 (fun i=>(cap i).ge)
    rw [covered,Finset.inter_comm]; exact (measurements q).2.2.1
  · intro q i pos
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    obtain ⟨h,hi⟩ := Finset.mem_inter.mp hx
    exact (meeting q i).mpr ⟨x,(Finset.mem_inter.mp h).1,hi⟩
  · intro q; rw [total]; exact (measurements q).2.1
  · intro q i; exact (Finset.card_le_card (Finset.inter_subset_left ..)).trans (measurements q).2.2.1
  · intro i
    rw [part_sum,←cap i]
    · apply Finset.card_le_card
      intro x hx
      obtain ⟨q,_,inside⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp inside).1).2,(Finset.mem_inter.mp inside).2⟩
    · intro q r ne
      have diff : (q:Address)≠(r:Address) := fun e=>ne (Subtype.ext e)
      have disj : Disjoint (own q) (own r) := owner_disjoint q r diff (letters [] t)
      exact disj.mono (fun _ h=>(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1)
        (fun _ h=>(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1)
  · intro q i
    have eq : cells q i=spots (i.val*l) (slice (mask t q) i.val l) ∩ spots (i.val*l) ((word (z i)).map Prod.snd) := by
      rw [crop,←zrow]; change (own q∩Z∩R i)=((own q∩R i)∩(Z∩R i)); ext; simp
    rw [eq]
    exact masked_marks _ _ Prod.snd _ ((size (bound q) i).trans (width _).symm)
  · intro q i no
    apply all_false (i.val*l)
    rw [crop,Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact no ((meeting q i).mpr ⟨x,Finset.mem_inter.mp hx⟩)
  · exact fun q i=>(measurements q).2.2.2 (i.val*l) l

#print axioms census
end WellNestedWordProblem.Quotient.ChartPositions
