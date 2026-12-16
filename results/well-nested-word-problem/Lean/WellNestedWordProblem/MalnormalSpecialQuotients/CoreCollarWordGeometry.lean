import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarNormalWords
import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCombination
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamGeometry

/-! A reduced word supplies a corridor in the actual development.
The core pieces are successive translates of the same core,
and consecutive boundary pieces are geometrically distinct. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open scoped Pointwise
noncomputable section

variable {G I V : Type} [Group G] [MulAction G V]
variable {H : Subgroup G} {R : I→Subgroup G}
variable {D : Distance V}
variable (B : Set V) (A : I→Set V)
variable (w : CoreCollarWord H R)

def movedCore (i : ℕ) : Set V :=
  w.prefixValue i • B

def boundaryMover (i : ℕ) (hi : i<w.letters.length) : G :=
  w.prefixValue i*w.letters[i].core.val

def movedBoundary (i : ℕ) (hi : i<w.letters.length) : Set V :=
  w.boundaryMover i hi • A w.letters[i].index

variable (stays : H≤MulAction.stabilizer G B)
variable (boundary : ∀ i,R i≤MulAction.stabilizer G (A i))
variable (distinct : ∀ i j (g : H),g.val • A i=A j → i=j)

theorem moved_core_at_start : movedCore B w 0=B := by
  change (1 : G) • B=B
  exact one_smul _ _

include stays in
theorem moved_core_at_end : movedCore B w w.letters.length=w.value • B := by
  rw [value_at_last,mul_smul]
  exact congrArg (w.prefixValue w.letters.length • ·) (show w.last.val • B=B from stays w.last.property).symm

include boundary distinct in
theorem adjacent_moved_boundaries_distinct
    (reduced : w.Reduced (fun i=>MulAction.stabilizer G (A i)))
    (i : ℕ) (hi : i+1<w.letters.length) :
    movedBoundary A w i (by omega)≠movedBoundary A w (i+1) hi := by
  intro eq
  have earlier : i<w.letters.length := by omega
  let x := w.letters[i]
  let y := w.letters[i+1]
  let t := w.boundaryMover i earlier
  have next : w.boundaryMover (i+1) hi=t*x.boundary.val*y.core.val := by
    rw [boundaryMover,w.prefix_succ i earlier]
    change (w.prefixValue i*(x.core.val*x.boundary.val))*y.core.val=
      ((w.prefixValue i*x.core.val)*x.boundary.val)*y.core.val
    simp only [mul_assoc]
  change t • A x.index=w.boundaryMover (i+1) hi • A y.index at eq
  rw [next,mul_smul (t*x.boundary.val) y.core.val,mul_smul t x.boundary.val] at eq
  have read : A x.index=x.boundary.val • (y.core.val • A y.index) := MulAction.injective t eq
  have fixes : x.boundary.val • A x.index=A x.index := boundary _ x.boundary.property
  have pulled : y.core.val • A y.index=A x.index :=
    (MulAction.injective x.boundary.val) (read.symm.trans fixes.symm)
  have label := distinct _ _ y.core pulled
  have same : y.core.val∈MulAction.stabilizer G (A x.index) := by
    change y.core.val • A x.index=A x.index
    exact (congrArg (fun j=>y.core.val • A j) label.symm).trans pulled
  exact reduced.2 i hi earlier label.symm same

private theorem convex_arc_stays {U : Set V} (convex : Convex D U) (p : Arc D)
    (first : p.first∈U) (last : p.last∈U) (i : ℕ) (hi : i≤p.n) : p.v i∈U := by
  apply convex p.first first p.last last (p.v i)
  rw [p.from_first _ hi,p.to_last _ hi,p.endpoints]
  omega

theorem convex_has_zero_tracking {U : Set V} (convex : Convex D U) :
    SetConvex D U 0 := by
  intro p first last i hi
  exact ⟨p.v i,convex_arc_stays convex p first last i hi,(D.refl _).le⟩

include stays boundary distinct in
theorem corridor_of_core_collar_word
    (geo : Geodesic D) (iso : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (cvB : Convex D B) (cvA : ∀ i,Convex D (A i)) (meets : ∀ i,(B∩A i).Nonempty) (base : V)
    (C M B' : ℕ)
    (far : ∀ i (r : R i),r.val∉H → ∀ x∈B,∀ y∈B,
      2*allowance C 0 M+max B' (3*C)<D.d x (r.val • y))
    (overlap : ∀ (g h : G) i j,g • A i≠h • A j→OverlapBound D (g • A i) (h • A j) (4*C) M)
    (reduced : w.Reduced (fun i=>MulAction.stabilizer G (A i))) :
    ∃ c : Corridor D C 0 M w.letters.length,
      (∀ i,c.black i=movedCore B w i) ∧
      (∀ i (hi : i<w.letters.length),c.red i=movedBoundary A w i hi) ∧
      ∀ i<w.letters.length,∀ x∈c.black i,∀ y∈c.black (i+1),
        2*allowance C 0 M+max B' (3*C)<D.d x y := by
  classical
  let n := w.letters.length
  let red (i : ℕ) : Set V := if hi : i<n then movedBoundary A w i hi else ∅
  have read (i : ℕ) (hi : i<n) : red i=movedBoundary A w i hi := dite_eq_left hi
  have step (i : ℕ) (hi : i<n) :
      w.prefixValue (i+1)=w.boundaryMover i hi*w.letters[i].boundary.val := by
    rw [w.prefix_succ i hi]
    exact (mul_assoc _ _ _).symm
  have p (i : ℕ) : ∃ p : Arc D,i<n →
      p.first∈movedCore B w i ∧ p.last∈movedCore B w (i+1) ∧
      p.first∈red i ∧ p.last∈red i := by
    by_cases hi : i<n
    · let k := w.letters[i]
      let t := w.boundaryMover i hi
      obtain ⟨a,inB,inA⟩ := meets k.index
      obtain ⟨q,starts,ends,_⟩ := geo (t • a) ((t*k.boundary.val) • a)
      refine ⟨q,fun _=>?_⟩
      rw [starts,ends,read i hi]
      refine ⟨⟨k.core.val • a,?_ ,?_⟩,?_ ,⟨a,inA,rfl⟩,?_⟩
      · have fixed : k.core.val • B=B := stays k.core.property
        exact fixed ▸ Set.smul_mem_smul_set inB
      · exact (mul_smul ..).symm
      · rw [movedCore,step i hi]
        exact Set.smul_mem_smul_set inB
      · have fixed : k.boundary.val • A k.index=A k.index := boundary _ k.boundary.property
        refine ⟨k.boundary.val • a,fixed ▸ Set.smul_mem_smul_set inA,(mul_smul ..).symm⟩
    · obtain ⟨q,_,_,_⟩ := geo base base
      exact ⟨q,fun h=>(hi h).elim⟩
  choose arcs chosen using p
  have convexRed (i : ℕ) (hi : i<n) : Convex D (red i) := by
    rw [read i hi]
    exact convex_translate_of_isometric iso (cvA w.letters[i].index) (w.boundaryMover i hi)
  have wide (i : ℕ) (hi : i<n) (x : V) (hx : x∈movedCore B w i)
      (y : V) (hy : y∈movedCore B w (i+1)) :
      2*allowance C 0 M+max B' (3*C)<D.d x y := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    let k := w.letters[i]
    let t := w.boundaryMover i hi
    have inside : k.core.val⁻¹ • u∈B := by
      have fixed : k.core.val⁻¹ • B=B := stays (H.inv_mem k.core.property)
      exact fixed ▸ Set.smul_mem_smul_set hu
    have near := far k.index k.boundary (reduced.1 i hi) _ inside _ hv
    have apart := iso t (k.core.val⁻¹ • u) (k.boundary.val • v)
    have atU : t • (k.core.val⁻¹ • u)=w.prefixValue i • u := by
      change (w.prefixValue i*k.core.val) • (k.core.val⁻¹ • u)=_
      rw [mul_smul,smul_inv_smul]
    rw [atU,←mul_smul,←step i hi] at apart
    exact near.trans_le apart.symm.le
  let c : Corridor D C 0 M n := ⟨movedCore B w,red,arcs,
    (fun i _=>convex_has_zero_tracking (convex_translate_of_isometric iso cvB (w.prefixValue i))),
    (fun i hi=>convex_has_zero_tracking (convexRed i hi)),
    (fun i hi j hj=>convex_arc_stays (convexRed i hi) (arcs i) (chosen i hi).2.2.1 (chosen i hi).2.2.2 j hj),
    (fun i hi=>(chosen i hi).1),(fun i hi=>(chosen i hi).2.1),
    (fun i hi x hx y hy=>lt_of_le_of_lt (by omega : 2*allowance C 0 M+3*C≤2*allowance C 0 M+max B' (3*C))
      (wide i hi x hx y hy)),by
      intro i hi
      rw [read i (by omega),read (i+1) hi,zero_add]
      exact overlap _ _ _ _ (adjacent_moved_boundaries_distinct A w boundary distinct reduced i hi)⟩
  exact ⟨c,fun _=>rfl,read,wide⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord.corridor_of_core_collar_word
