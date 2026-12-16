import WellNestedWordProblem.CubicalGeometry.FillingMassPotentials

/-! A least filling diagram with a bounded exterior and a positive hole
number must have a matching hole and exterior port, once the filling
avoids a fixed finite ordinary ball. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

def Deep (m : Marking ev) (N : (i : I) → Subgroup (P i)) (B : Nat) :=
  ∀i,∀h : N i,h≠1 → B<m.norm.len (h.val:G)

def Contact (s : Tape P) :=
  ∃u∈(s.insideSites 1).filterMap Tape.siteTag,u∈(s.sites 1).filterMap Tape.siteTag

theorem Deep.mono {N : (i : I) → Subgroup (P i)} {B b : Nat} (h : Deep m N B) (le : b≤B) : Deep m N b :=
  fun i x nz => le.trans_lt (h i x nz)

theorem boundary_contact [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      ∀ (w : List (Letter P)) (s : Tape P), LeastDiagram N (cutLength m P) w s → s.arranged →
      (∀q<s.holes,PeripherallyExact P N q) → Deep m N (D*(5+w.length)) → (∀a∈w,Small m a) →
      0<s.holes → Contact s := by
  classical
  obtain ⟨D,bound⟩ := Potentials.linear C Q hyp qc am
  refine ⟨D,?_⟩
  intro N normal w s best arrangement known deep small pos
  let _ := normal
  obtain ⟨v,active,total⟩ := distance_potentials m (s.insideSites 1) (best.distinct_segments arrangement known)
    (s.inner_peripheral 1 best.typed)
  have matched (u) (hu : u∈v.active) : 0<s.hitCount u 1 := by
    have present := List.count_pos_iff.mpr ((active u).mp hu)
    exact present.trans_le (s.inside_tag_count 1 u arrangement best.typed best.reduced known)
  have prop (u) (hu : u∈v.active) := s.render_measure 1 u (v.value u) (best.no_matched_cut u (matched u hu))
  have covers : v.covers (s.render m 1) := fun u hu => (prop u hu).1
  have closed : Chain 1 1 (s.render m 1) := by simpa [best.closed] using (s.render_walk 1 (m:=m))
  have cap := bound v _ 1 closed covers
  by_contra untouched
  have zero (u) (hu : u∈v.active) : siteSum u (v.value u) (s.sites 1)=0 := by
    apply List.sum_eq_zero
    intro z mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    have none_ : Tape.siteTag p≠some u := fun tag => untouched
      ⟨u,(active u).mp hu,List.mem_filterMap.mpr ⟨p,hp,tag⟩⟩
    simp [siteCharge,none_]
  have val : v.score (s.render m 1)=↑(((s.insideSites 1).map (weight m)).sum) := by
    rw [Potentials.score,←total]
    exact Finset.sum_congr rfl (fun u hu => by simpa [zero u hu] using (prop u hu).2)
  rw [val] at cap
  have cap_ : ((s.insideSites 1).map (weight m)).sum ≤ D*((s.render m 1).length+1) := by exact_mod_cast cap
  have mass := kernel_mass m _ deep s 1 best.typed best.reduced
  have words := s.arranged_count arrangement
  rw [best.outside] at words
  have size := s.render_length 1 best.typed (by rwa [best.outside])
  have num : (s.render m 1).length+1≤s.holes*(5+w.length) := by
    have a := Nat.mul_le_mul_left w.length (show 1≤s.holes from pos)
    nlinarith
  have combine := Nat.mul_le_mul_left D num
  rw [show D*(s.holes*(5+w.length))=s.holes*(D*(5+w.length)) by ring] at combine
  rw [Nat.mul_add,Nat.mul_one] at mass
  omega

#print axioms boundary_contact
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
