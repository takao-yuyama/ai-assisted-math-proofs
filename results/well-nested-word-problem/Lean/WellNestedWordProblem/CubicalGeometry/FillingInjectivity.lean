import WellNestedWordProblem.CubicalGeometry.FillingExteriorSurgery

/-! Sufficiently long relative fillings embed each peripheral quotient
and are injective on prescribed finite ordinary balls. Both assertions
are deduced from the least cut diagrams in this development. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

theorem Tape.no_holes (s : Tape P) (n : s.holes=0) : s.walk=read s.outer := by
  induction s with
  | nil => rfl
  | write a r ih => exact congrArg (a.value*·) (ih n)
  | graft => simp [holes] at n

theorem ordinary_word (m : Marking ev) (P : I → Subgroup G) (g : G) :
    ∃w : List (Letter P), read w=g ∧ w.length=m.norm.len g ∧ (∀a∈w, Small m a) ∧
      ∀a∈w,∃h,a=Letter.ordinary h := by
  obtain ⟨r,word,len⟩ := m.shortest g
  let emit (t : T) : Letter P := .ordinary (ev t)
  have eq (s : List T) : read (s.map emit)=MullerSchupp.GrammarDifferences.read ev s := by
    induction s with
    | nil => rfl
    | cons a s ih => change ev a * read (s.map emit) = _; rw [ih]; rfl
  refine ⟨r.map emit,(eq _).trans word,by simpa using len,?_,?_⟩
  · intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    have b := m.read_le [c]
    change m.norm.len (ev c * 1)≤1 at b
    simpa [Small,emit] using b
  · intro a ha; obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨ev c,rfl⟩

theorem long_injective [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀(L : Nat) {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      Deep m N (D*(6+L)) →
      (∀i,∀h : P i, (h:G)∈Subgroup.normalClosure (relations P N) ↔ h∈N i) ∧
      (∀g∈Subgroup.normalClosure (relations P N), m.norm.len g≤L → g=1) := by
  classical
  obtain ⟨D,contact⟩ := boundary_contact C Q hyp qc am
  refine ⟨D,?_⟩
  intro L N normal deep
  let _ := normal
  have per (q : Nat) : PeripherallyExact P N q := by
    induction q using Nat.strongRecOn with
    | ind q prev =>
      intro i h fs short val
      let w := [Letter.peripheral i h⁻¹]
      have eq : product fs*read w=1 := by simp [w,read,Letter.value,val]
      obtain ⟨star,len⟩ := star_diagram fs w eq
      obtain ⟨first,least_⟩ := least_diagram (cutLength m P) w ((exists_diagram_iff w).mp ⟨_,star⟩)
      obtain ⟨best,form⟩ := least_.arrange
      let s := first.normalize
      have cap : s.holes≤q := (best.leastHoles _ star).trans (len ▸ short)
      by_cases none_ : s.holes=0
      · have zero := s.no_holes none_
        rw [best.closed,best.outside] at zero
        have h0 : (h:G)=1 := by simpa [w,read,Letter.value] using zero
        exact (Subtype.ext h0 : h=1) ▸ (N i).one_mem
      · have known : ∀n<s.holes,PeripherallyExact P N n := fun n ns => prev n (by omega)
        have meet := contact normal w s best form known
          (deep.mono (Nat.mul_le_mul_left D (by simp [w]))) (by simp [w,Small]) (by omega)
        obtain ⟨u,inner,outer⟩ := meet
        have matched := (List.count_pos_iff.mpr inner).trans_le (s.inside_tag_count 1 u form best.typed best.reduced known)
        obtain ⟨l,r,j,b,k,shape,rel,ts,size,closed⟩ := change_exterior s best.typed best.closed u matched outer
        rw [best.outside] at shape
        have wl := congrArg List.length shape
        simp [w] at wl
        obtain rfl : l=[] := List.length_eq_zero_iff.mp (by omega)
        obtain rfl : r=[] := List.length_eq_zero_iff.mp (by omega)
        have atom : Letter.peripheral i h⁻¹=Letter.peripheral j b := (List.cons.inj shape).1
        cases atom
        have old : product ts=((k⁻¹:P i):G) := by
          have rhs : product ts*(k:G)=1 := by simpa [read,Letter.value] using closed
          exact eq_inv_of_mul_eq_one_left rhs
        have kn := known ts.length (by omega) i k⁻¹ ts le_rfl old
        simpa [mul_assoc] using (N i).mul_mem kn rel
  constructor
  · intro i h
    constructor
    · intro mem; obtain ⟨fs,eq⟩ := (in_kernel_iff _).mp mem
      exact per fs.length i h fs le_rfl eq
    · intro member; exact Subgroup.subset_normalClosure ⟨i,⟨h,member⟩,rfl⟩
  · intro g mem small
    obtain ⟨w,value,len,allowed,letters⟩ := ordinary_word m P g
    obtain ⟨s,least_⟩ := least_diagram (cutLength m P) w (value ▸ mem)
    obtain ⟨best,form⟩ := least_.arrange
    by_cases zero : s.normalize.holes=0
    · have empty := s.normalize.no_holes zero
      rw [best.closed,best.outside,value] at empty
      exact empty.symm
    · obtain ⟨u,_,outside⟩ := contact normal w _ best form (fun n _ => per n)
        (deep.mono (Nat.mul_le_mul_left D (by omega))) allowed (by omega)
      obtain ⟨p,hp,tag⟩ := List.mem_filterMap.mp outside
      have ext : p.2∈w := best.outside ▸ s.normalize.site_values 1 ▸ List.mem_map_of_mem hp
      obtain ⟨a,eq⟩ := letters _ ext
      cases p with | mk y l =>
        change l=Letter.ordinary a at eq
        subst l; contradiction

#print axioms long_injective
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
