import WellNestedWordProblem.CubicalGeometry.FillingGeodesicPieces

/-! Compress each unbroken exterior geodesic to one side. The cut
segments and the actual charged inside segments keep their original
orientation and tags. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
namespace Tape

theorem Pieces.develop {s : Tape P} {n} (p : Pieces m s n) (v : Potentials m P) (x : G)
    {N : (i : I) → Subgroup (P i)} (good : s.Good N)
    (cuts : ∀u∈v.active, ¬s.meets (cutLength m P) u x)
    (outerMiss : ∀u∈v.active, u∉(s.sites x).filterMap siteTag) :
    ∃ arcs : List (TaggedArc m P), Chain x (x*s.walk) arcs ∧ v.covers arcs ∧
      arcs.length+s.outer.length ≤ s.writes+2*s.holes+n ∧
      ∀u∈v.active,Charges u (v.value u) arcs=siteSum u (v.value u) (s.insideSites x) := by
  classical
  induction p generalizing x with
  | empty => exact ⟨[],by simp [walk,Chain],fun _ _ _ h => (List.not_mem_nil h).elim,le_rfl,fun _ _ => rfl⟩
  | text w h =>
    let a := spelled x w h
    have avoids (u) (hu : u∈v.active) : a.avoids u := spelled_avoids x w h u (outerMiss u hu)
    refine ⟨[a],?_,?_,by simp [Nat.add_comm],?_⟩
    · exact ⟨spelled_first ..,by simp [a,Chain]⟩
    · intro u hu b hb bad
      obtain rfl := List.mem_singleton.mp hb
      exact (bad (avoids u hu)).elim
    · intro u hu
      have no : ¬(a.path.n=1 ∧ a.tag 0=some u) := fun ⟨n,t⟩ => avoids u hu 0 (by omega) t
      simp [charge,no,siteSum,Charges]
  | cut t i b =>
    let c := graft t i b .nil
    refine ⟨c.render m x,c.render_walk x,?_,?_,?_⟩
    · exact fun u hu => (c.render_measure x u (v.value u) (cuts u hu)).1
    · have bound := c.render_length (m:=m) x good (by simp [c,outer])
      simpa [c,outer] using bound
    · intro u hu; simpa [c,sites,siteSum] using (c.render_measure x u (v.value u) (cuts u hu)).2
  | @join a b n k pa pb ia ib =>
    obtain ⟨ha,hb⟩ := (good_join a b).mp good
    have no (u) (hu : u∈v.active) := not_or.mp (fun h => cuts u hu ((meets_join _ _ _ _ _).mpr h))
    have noSites (u) (hu : u∈v.active) :
        u∉(a.sites x).filterMap siteTag ∧ u∉(b.sites (x*a.walk)).filterMap siteTag := by
      have z := outerMiss u hu
      simpa only [sites_join,List.filterMap_append,List.mem_append,not_or] using z
    obtain ⟨l,wl,cl,ll,ml⟩ := ia x ha (fun u hu => (no u hu).1) (fun u hu => (noSites u hu).1)
    obtain ⟨r,wr,cr,lr,mr⟩ := ib (x*a.walk) hb (fun u hu => (no u hu).2) (fun u hu => (noSites u hu).2)
    refine ⟨l++r,(chain_append l r).mpr ⟨_,wl,by simpa [mul_assoc] using wr⟩,?_,?_,?_⟩
    · intro u hu d hd
      exact (List.mem_append.mp hd).elim (cl u hu d) (cr u hu d)
    · simp only [List.length_append,outer_join,writes_join,holes_join]; omega
    · intro u hu; rw [insideSites_join,siteSum_append,charges_append,ml u hu,mr u hu]

end Tape

theorem geodesic_contact [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      ∀ (W : List (List (Letter P))) (s : Tape P), LeastDiagram N (cutLength m P) W.flatten s → s.arranged →
      (∀q<s.holes,PeripherallyExact P N q) → Deep m N (D*(5+W.length)) → (∀w∈W,Straight m w) →
      0<s.holes → Contact s := by
  classical
  obtain ⟨D,bound⟩ := Potentials.linear C Q hyp qc am
  refine ⟨D,?_⟩
  intro N normal W s best arranged known deep straight pos
  let _ := normal
  obtain ⟨v,active,total⟩ := distance_potentials m (s.insideSites 1) (best.distinct_segments arranged known)
    (s.inner_peripheral 1 best.typed)
  by_contra miss
  have no (u) (hu : u∈v.active) := best.no_matched_cut u
    ((List.count_pos_iff.mpr ((active u).mp hu)).trans_le (s.inside_tag_count 1 u arranged best.typed best.reduced known))
  obtain ⟨k,hk,parts⟩ := s.boundary_pieces W best.outside.symm straight
  obtain ⟨arcs,walk,whole,len,charges⟩ := parts.develop v 1 best.typed no
    (fun u hu outside => miss ⟨u,(active u).mp hu,outside⟩)
  have cap := bound v arcs 1 (by simpa [best.closed] using walk) whole
  have val : v.score arcs=↑(((s.insideSites 1).map (weight m)).sum) := by
    rw [Potentials.score,←total]; exact Finset.sum_congr rfl charges
  rw [val] at cap
  have top : ((s.insideSites 1).map (weight m)).sum ≤ D*(arcs.length+1) := by exact_mod_cast cap
  have words := s.arranged_count arranged
  have mass := kernel_mass m _ deep s 1 best.typed best.reduced
  have num : arcs.length+1≤s.holes*(5+W.length) := by
    have a := Nat.mul_le_mul_left W.length (show 1≤s.holes from pos)
    nlinarith
  have mult := Nat.mul_le_mul_left D num
  rw [show D*(s.holes*(5+W.length))=s.holes*(D*(5+W.length)) by ring] at mult
  rw [Nat.mul_add,Nat.mul_one] at mass
  omega

#print axioms geodesic_contact
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
