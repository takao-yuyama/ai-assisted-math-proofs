import WellNestedWordProblem.CubicalGeometry.FillingGeodesicContact

/-! A bounded number of quotient geodesic sides can be lifted
simultaneously to a closed polygon upstairs. Here admissibility
records any boundary constraints preserved by changing one peripheral
letter within its filling coset, including the full sequence of its
projected letters. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

private theorem close_prepared {N : (i : I) → Subgroup (P i)} [∀i,(N i).Normal]
    (per : ∀q, PeripherallyExact P N q) (A Ready : List (Letter P) → Prop)
    (prepare : ∀w,A w → ∃v,A v ∧ Ready v ∧ read v=read w)
    (meet : ∀w,A w → Ready w → ∀s,LeastDiagram N (cutLength m P) w s → s.arranged → 0<s.holes → Contact s)
    (stable : ∀ (l r : List (Letter P)) (i : I) (h k : P i), k*h⁻¹∈N i →
        Ready (l++.peripheral i h::r) → A (l++.peripheral i h::r) → A (l++.peripheral i k::r))
    (witness : ∃w, A w ∧ read w ∈ Subgroup.normalClosure (relations P N)) : ∃w, A w ∧ read w=1 := by
  classical
  obtain ⟨w,hw,member⟩ := witness
  obtain ⟨fs,value⟩ := (in_kernel_iff (read w)⁻¹).mp ((Subgroup.normalClosure _).inv_mem member)
  have reduceHoles (q : Nat) (w : List (Letter P)) (hw : A w) (fs : List (Hole P N))
      (small : fs.length≤q) (eq : product fs*read w=1) : (∃w, A w ∧ read w=1) := by
    induction q using Nat.strongRecOn generalizing w fs with
    | ind q prev =>
      obtain ⟨v,hv,ready,same⟩ := prepare w hw
      obtain ⟨star,len⟩ := star_diagram fs v (same ▸ eq)
      obtain ⟨first,min_⟩ := least_diagram (cutLength m P) v ((exists_diagram_iff v).mp ⟨_,star⟩)
      obtain ⟨best,form⟩ := min_.arrange
      let s := first.normalize
      have cap : s.holes≤q := (best.leastHoles _ star).trans (len ▸ small)
      by_cases none_ : s.holes=0
      · have zero := s.no_holes none_
        rw [best.closed,best.outside] at zero
        exact ⟨v,hv,zero.symm⟩
      · obtain ⟨u,inner,outer⟩ := meet v hv ready s best form (by omega)
        have hits := (List.count_pos_iff.mpr inner).trans_le (s.inside_tag_count 1 u form best.typed best.reduced (fun k _ => per k))
        obtain ⟨l,r,i,h,k,pat,new_,ts,size,closed⟩ := change_exterior s best.typed best.closed u hits outer
        rw [best.outside] at pat
        exact prev ts.length (by omega) _ (stable l r i h k new_ (pat ▸ ready) (pat ▸ hv)) ts le_rfl closed
  exact reduceHoles fs.length w hw fs le_rfl (by simp [value])


private theorem close_admissible {N : (i : I) → Subgroup (P i)} [∀i,(N i).Normal]
    (per : ∀q, PeripherallyExact P N q) (A : List (Letter P) → Prop)
    (meet : ∀w,A w → ∀s,LeastDiagram N (cutLength m P) w s → s.arranged → 0<s.holes → Contact s)
    (stable : ∀ (l r : List (Letter P)) (i : I) (h k : P i), k*h⁻¹∈N i →
        A (l++.peripheral i h::r) → A (l++.peripheral i k::r))
    (witness : ∃w, A w ∧ read w ∈ Subgroup.normalClosure (relations P N)) : ∃w, A w ∧ read w=1 := by
  exact close_prepared (m:=m) per A (fun _ => True) (fun w hw => ⟨w,hw,trivial,rfl⟩)
    (fun w hw _ => meet w hw) (fun l r i h k e _ => stable l r i h k e) witness


theorem lift_prepared_polygon [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ (n : Nat) {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      Deep m N (D*(6+n)) → ∀A Ready : List (Letter P) → Prop,
      (∀w,A w → ∃v,A v ∧ Ready v ∧ read v=read w) →
      (∀w,Ready w → ∃ W : List (List (Letter P)), W.flatten=w ∧ W.length≤n ∧ ∀v∈W,Straight m v) →
      (∀ (l r : List (Letter P)) (i : I) (h k : P i), k*h⁻¹∈N i →
        Ready (l++.peripheral i h::r) → A (l++.peripheral i h::r) → A (l++.peripheral i k::r)) →
      (∃w, A w ∧ read w ∈ Subgroup.normalClosure (relations P N)) → ∃w, A w ∧ read w=1 := by
  classical
  obtain ⟨D,contact⟩ := geodesic_contact C Q hyp qc am
  obtain ⟨E,exact_⟩ := long_injective C Q hyp qc am
  refine ⟨max D E,?_⟩
  intro n N normal deep A Ready prepare sides stable witness
  let _ := normal
  have safe := (exact_ n normal (deep.mono (Nat.mul_le_mul_right _ (Nat.le_max_right D E)))).1
  have per (q : Nat) : PeripherallyExact P N q := by
    intro i h fs _ eq
    exact (safe i h).mp ((in_kernel_iff _).mpr ⟨fs,eq⟩)
  apply close_prepared (m:=m) per A Ready prepare _ stable witness
  intro w _ ready s best form pos
  obtain ⟨W,flat,hn,spelling⟩ := sides w ready
  have depth := deep.mono (Nat.mul_le_mul (Nat.le_max_left D E) (by omega : 5+W.length≤6+n))
  exact contact normal W s (flat.symm ▸ best) form (fun k _ => per k) depth spelling pos

theorem lift_polygon [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ (n : Nat) {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      Deep m N (D*(6+n)) → ∀A : List (Letter P) → Prop,
      (∀w,A w → ∃ W : List (List (Letter P)), W.flatten=w ∧ W.length≤n ∧ ∀v∈W,Straight m v) →
      (∀ (l r : List (Letter P)) (i : I) (h k : P i), k*h⁻¹∈N i →
        A (l++.peripheral i h::r) → A (l++.peripheral i k::r)) →
      (∃w, A w ∧ read w ∈ Subgroup.normalClosure (relations P N)) → ∃w, A w ∧ read w=1 := by
  obtain ⟨D,lift_⟩ := lift_prepared_polygon C Q hyp qc am
  refine ⟨D,?_⟩
  intro n N normal deep A sides stable witness
  exact lift_ n normal deep A A (fun w hw => ⟨w,hw,hw,rfl⟩) sides
    (fun l r i h k e _ => stable l r i h k e) witness


theorem lift_bounded [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ (n : Nat) {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      Deep m N (D*(6+n)) → ∀A : List (Letter P) → Prop,
      (∀w,A w → w.length≤n ∧ ∀a∈w,Small m a) →
      (∀ (l r : List (Letter P)) (i : I) (h k : P i), k*h⁻¹∈N i →
        A (l++.peripheral i h::r) → A (l++.peripheral i k::r)) →
      (∃w, A w ∧ read w ∈ Subgroup.normalClosure (relations P N)) → ∃w, A w ∧ read w=1 := by
  classical
  obtain ⟨D,contact⟩ := boundary_contact C Q hyp qc am
  obtain ⟨E,exact_⟩ := long_injective C Q hyp qc am
  refine ⟨max D E,?_⟩
  intro n N normal deep A size stable witness
  let _ := normal
  have safe := (exact_ n normal (deep.mono (Nat.mul_le_mul_right _ (Nat.le_max_right D E)))).1
  have per (q : Nat) : PeripherallyExact P N q := fun i h fs _ eq => (safe i h).mp ((in_kernel_iff _).mpr ⟨fs,eq⟩)
  apply close_admissible (m:=m) per A _ stable witness
  intro w hw s best form pos
  obtain ⟨len,small⟩ := size w hw
  exact contact normal w s best form (fun k _ => per k)
    (deep.mono (Nat.mul_le_mul (Nat.le_max_left D E) (by omega : 5+w.length≤6+n))) small pos

#print axioms lift_bounded
#print axioms lift_polygon
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
