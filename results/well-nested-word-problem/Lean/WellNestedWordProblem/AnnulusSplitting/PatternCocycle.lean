import WellNestedWordProblem.AnnulusSplitting.PatternErasure

/-! The contributions on the oriented boundary of a lifted triangle
cancel in pairs, one pair for each cooriented normal arc. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set SimpleGraph WellNestedWordProblem.Geometry.NormalPattern.LiftedCell WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct rightAct_one)

variable {V G A P : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (s : NormalType (LiftIncidence v A) P)

private theorem edgeBase_of_endpoints {e : LiftedCell v A 2} {x y : V × A}
    (ex : e.HasVertex x) (ey : e.HasVertex y) (ne : x.1 ≠ y.1) :
    e.base.val = {x.1,y.1} := by
  symm
  exact Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ex.member,Finset.singleton_subset_iff.mpr ey.member⟩)
    (by rw [e.base.property.2,Finset.card_pair ne])

private theorem incidence_of_endpoints {e : LiftedCell v A 2} {f : LiftedCell v A 3}
    {x y : V × A} (ex : e.HasVertex x) (ey : e.HasVertex y) (fx : f.HasVertex x)
    (fy : f.HasVertex y) (ne : x.1 ≠ y.1) : e.Incidence f := by
  have ends := edgeBase_of_endpoints ex ey ne
  refine ⟨?_, fun i => ?_⟩
  · rw [ends]
    exact Finset.insert_subset_iff.mpr ⟨fx.member,Finset.singleton_subset_iff.mpr fy.member⟩
  · have mem := (congrArg (fun cell : Finset V => i.val ∈ cell) ends).mp i.property
    rw [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with same | same
    · have eq : i = ⟨x.1,ex.member⟩ := Subtype.ext same
      subst i
      exact fx.sheet.trans ex.sheet.symm
    · have eq : i = ⟨y.1,ey.member⟩ := Subtype.ext same
      subst i
      exact fy.sheet.trans ey.sheet.symm

private theorem triangle_sides {e : LiftedCell v A 2} {f : LiftedCell v A 3}
    (inc : e.Incidence f) {x y z : V × A} (corners : f.base.val = {x.1,y.1,z.1})
    (fx : f.HasVertex x) (fy : f.HasVertex y) (fz : f.HasVertex z) :
    (e.HasVertex x ∧ e.HasVertex y) ∨ (e.HasVertex y ∧ e.HasVertex z) ∨
      (e.HasVertex z ∧ e.HasVertex x) := by
  obtain ⟨i,j,ne,ends⟩ := Finset.card_eq_two.mp e.base.property.2
  have ie : i ∈ e.base.val := by rw [ends]; simp
  have je : j ∈ e.base.val := by rw [ends]; simp
  have im := inc.base_subset ie
  have jm := inc.base_subset je
  rw [corners,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at im jm
  rcases im with ei | ei | ei <;> rcases jm with ej | ej | ej
  · exact (ne (ei.trans ej.symm)).elim
  · exact Or.inl ⟨inc.hasVertex_of_mem fx (ei ▸ ie),inc.hasVertex_of_mem fy (ej ▸ je)⟩
  · exact Or.inr (Or.inr ⟨inc.hasVertex_of_mem fz (ej ▸ je),inc.hasVertex_of_mem fx (ei ▸ ie)⟩)
  · exact Or.inl ⟨inc.hasVertex_of_mem fx (ej ▸ je),inc.hasVertex_of_mem fy (ei ▸ ie)⟩
  · exact (ne (ei.trans ej.symm)).elim
  · exact Or.inr (Or.inl ⟨inc.hasVertex_of_mem fy (ei ▸ ie),inc.hasVertex_of_mem fz (ej ▸ je)⟩)
  · exact Or.inr (Or.inr ⟨inc.hasVertex_of_mem fz (ei ▸ ie),inc.hasVertex_of_mem fx (ej ▸ je)⟩)
  · exact Or.inr (Or.inl ⟨inc.hasVertex_of_mem fy (ej ▸ je),inc.hasVertex_of_mem fz (ei ▸ ie)⟩)
  · exact (ne (ei.trans ej.symm)).elim

private noncomputable def cyclicPoint (sign : P → V → ℤ) (p : P) (x y z : V × A) : ℤ :=
  s.pointCrossing sign p x y + s.pointCrossing sign p y z + s.pointCrossing sign p z x

private theorem cyclicPoint_rotate (sign : P → V → ℤ) (p : P) (x y z : V × A) :
    s.cyclicPoint sign p x y z = s.cyclicPoint sign p y z x := by
  unfold cyclicPoint
  omega

private theorem cyclicPoint_on_first {sign : P → V → ℤ} {p : P} {x y z : V × A}
    (ex : (s.edge p).HasVertex x) (ey : (s.edge p).HasVertex y)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1) :
    s.cyclicPoint sign p x y z = sign p x.1 := by
  have off : ¬ (s.edge p).HasVertex z := fun ez =>
    (eq_end_of_hasVertex ex ey ez xy).elim (fun h => zx (congrArg Prod.fst h))
      (fun h => yz (congrArg Prod.fst h.symm))
  simp [cyclicPoint,pointCrossing,ex,ey,off,xy]

/-- A single incident marker is counted once on a triangle's boundary
when every marked edge contributes one. -/
theorem unitPointCrossing_boundary (g : Germ (LiftIncidence v A) s.edge) {x y z : V × A}
    (corners : g.face.base.val = {x.1,y.1,z.1})
    (fx : g.face.HasVertex x) (fy : g.face.HasVertex y) (fz : g.face.HasVertex z)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1) :
    s.pointCrossing (fun _ _ => 1) g.vertex x y +
      s.pointCrossing (fun _ _ => 1) g.vertex y z +
      s.pointCrossing (fun _ _ => 1) g.vertex z x = 1 := by
  change s.cyclicPoint (fun _ _ => 1) g.vertex x y z = 1
  rcases triangle_sides g.property corners fx fy fz with ⟨ex,ey⟩ | ⟨ey,ez⟩ | ⟨ez,ex⟩
  · exact s.cyclicPoint_on_first ex ey xy yz zx
  · rw [s.cyclicPoint_rotate]
    exact s.cyclicPoint_on_first ey ez yz zx xy
  · rw [s.cyclicPoint_rotate, s.cyclicPoint_rotate (fun _ _ => 1) g.vertex y z x]
    exact s.cyclicPoint_on_first ez ex zx xy yz

theorem edge_eq_of_two_endpoints {e d : LiftedCell v A 2} {x y : V × A}
    (ex : e.HasVertex x) (ey : e.HasVertex y) (dx : d.HasVertex x) (dy : d.HasVertex y) (ne : x.1 ≠ y.1) :
    e = d :=
  eq_of_base_and_sheet (Subtype.ext ((edgeBase_of_endpoints ex ey ne).trans
    (edgeBase_of_endpoints dx dy ne).symm)) ex.member dx.member (ex.sheet.trans dx.sheet.symm)

private theorem arc_boundary_cancel_first {sign : P → V → ℤ} (orient : s.Coorientation sign)
    (g : Germ (LiftIncidence v A) s.edge) {x y z : V × A}
    (corners : g.face.base.val = {x.1,y.1,z.1})
    (fx : g.face.HasVertex x) (fy : g.face.HasVertex y) (fz : g.face.HasVertex z)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1)
    (ex : (s.edge g.vertex).HasVertex x) (ey : (s.edge g.vertex).HasVertex y) :
    s.cyclicPoint sign g.vertex x y z + s.cyclicPoint sign (s.other g).vertex x y z = 0 := by
  rw [s.cyclicPoint_on_first ex ey xy yz zx]
  rcases triangle_sides (s.other_incidence g) corners fx fy fz with ⟨dx,dy⟩ | ⟨dy,dz⟩ | ⟨dz,dx⟩
  · have base := (edgeBase_of_endpoints dx dy xy).trans (edgeBase_of_endpoints ex ey xy).symm
    exact (s.other_edge g (eq_of_same_base_incident (by decide) (s.other_incidence g)
      g.property (Subtype.ext base))).elim
  · rw [s.cyclicPoint_rotate sign (s.other g).vertex x y z, s.cyclicPoint_on_first dy dz yz zx xy,
      ← orient.across g ey.member dy.member, orient.reverse _ ex.member ey.member xy, add_neg_cancel]
  · rw [s.cyclicPoint_rotate sign (s.other g).vertex x y z,
      s.cyclicPoint_rotate sign (s.other g).vertex y z x, s.cyclicPoint_on_first dz dx zx xy yz,
      orient.reverse _ dx.member dz.member zx.symm, ← orient.across g ex.member dx.member, add_neg_cancel]

private theorem arc_boundary_cancel {sign : P → V → ℤ} (orient : s.Coorientation sign)
    (g : Germ (LiftIncidence v A) s.edge) {x y z : V × A}
    (corners : g.face.base.val = {x.1,y.1,z.1})
    (fx : g.face.HasVertex x) (fy : g.face.HasVertex y) (fz : g.face.HasVertex z)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1) :
    s.cyclicPoint sign g.vertex x y z + s.cyclicPoint sign (s.other g).vertex x y z = 0 := by
  rcases triangle_sides g.property corners fx fy fz with ⟨ex,ey⟩ | ⟨ey,ez⟩ | ⟨ez,ex⟩
  · exact s.arc_boundary_cancel_first orient g corners fx fy fz xy yz zx ex ey
  · have rot : g.face.base.val = {y.1,z.1,x.1} := by
      rw [corners]
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [s.cyclicPoint_rotate sign g.vertex x y z,s.cyclicPoint_rotate sign (s.other g).vertex x y z]
    exact s.arc_boundary_cancel_first orient g rot fy fz fx yz zx xy ey ez
  · have rot : g.face.base.val = {z.1,x.1,y.1} := by
      rw [corners]
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [s.cyclicPoint_rotate sign g.vertex x y z,s.cyclicPoint_rotate sign g.vertex y z x,
      s.cyclicPoint_rotate sign (s.other g).vertex x y z,
      s.cyclicPoint_rotate sign (s.other g).vertex y z x]
    exact s.arc_boundary_cancel_first orient g rot fz fx fy zx xy yz ez ex

/-- The arc endpoints in a specified lifted triangle. -/
def faceGerms (f : LiftedCell v A 3) :=
  {g : Germ (LiftIncidence v A) s.edge // g.face = f}

private def faceGermEquiv (f : LiftedCell v A 3) :
    {p : P // (s.edge p).Incidence f} ≃ s.faceGerms f where
  toFun p := ⟨⟨(p.val,f),p.property⟩,rfl⟩
  invFun g := ⟨g.val.vertex,(congrArg (fun c => (s.edge g.val.vertex).Incidence c)
    g.property).mp g.val.property⟩
  left_inv _ := rfl
  right_inv g := Subtype.ext (Subtype.ext (Prod.ext rfl g.property.symm))

/-- Exchange the two germs of each normal arc in the triangle. -/
def pairFaceGerms (f : LiftedCell v A 3) : s.faceGerms f ≃ s.faceGerms f where
  toFun g := ⟨s.other g.val,(s.other_face g.val).trans g.property⟩
  invFun g := ⟨s.other g.val,(s.other_face g.val).trans g.property⟩
  left_inv g := Subtype.ext (s.other_other g.val)
  right_inv g := Subtype.ext (s.other_other g.val)

instance instFiniteFaceGerms (f : LiftedCell v A 3) [Finite P] : Finite (s.faceGerms f) :=
  Finite.of_injective (s.faceGermEquiv f).symm (s.faceGermEquiv f).symm.injective

/-- A coefficient supported on the pattern points incident to a face
can be summed over the germs of that face. -/
theorem finsum_eq_faceGerms {f : LiftedCell v A 3} (coeff : P → ℤ)
    (off : ∀ ⦃p : P⦄, ¬ (s.edge p).Incidence f → coeff p = 0) :
    (∑ᶠ p : P, coeff p) = ∑ᶠ g : s.faceGerms f, coeff g.val.vertex := by
  have restrict :
      (∑ᶠ p : P, coeff p) = ∑ᶠ p : {p : P // (s.edge p).Incidence f}, coeff p.val := by
    rw [finsum_subtype_eq_finsum_cond]
    let support : Set P := {p : P | (s.edge p).Incidence f}
    change _ = ∑ᶠ p ∈ support, coeff p
    rw [finsum_mem_def]
    apply finsum_congr
    intro p
    by_cases inFace : p ∈ support
    · exact (Set.indicator_of_mem inFace coeff).symm
    · rw [Set.indicator_of_notMem inFace, off inFace]
  exact restrict.trans (finsum_comp_equiv (s.faceGermEquiv f) (f := fun g => coeff g.val.vertex))

/-- On an edge of the face, the incident germs account for every term of
the oriented edge crossing. -/
theorem signedEdgeCrossing_eq_faceGermSum (sign : P → V → ℤ)
    {f : LiftedCell v A 3} {x y : V × A} (fx : f.HasVertex x) (fy : f.HasVertex y) :
    s.signedEdgeCrossing sign x y =
      ∑ᶠ g : s.faceGerms f, s.pointCrossing sign g.val.vertex x y := by
  apply s.finsum_eq_faceGerms
  intro p outside
  have absent : ¬ ((s.edge p).HasVertex x ∧ (s.edge p).HasVertex y ∧ x.1 ≠ y.1) :=
    fun h => outside (incidence_of_endpoints h.1 h.2.1 fx fy h.2.2)
  simp [pointCrossing,absent]

variable [Finite P]

/-- The signed crossing of a finite cooriented normal pattern sums to zero
on the cyclic boundary of every lifted triangle. -/
theorem signedEdgeCrossing_boundary {sign : P → V → ℤ} (orient : s.Coorientation sign)
    {f : LiftedCell v A 3} {x y z : V × A} (corners : f.base.val = {x.1,y.1,z.1})
    (fx : f.HasVertex x) (fy : f.HasVertex y) (fz : f.HasVertex z)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1) :
    s.signedEdgeCrossing sign x y + s.signedEdgeCrossing sign y z +
      s.signedEdgeCrossing sign z x = 0 := by
  let coeff (p : P) := s.cyclicPoint sign p x y z
  let term (g : s.faceGerms f) := coeff g.val.vertex
  have pair (g : s.faceGerms f) : term ((s.pairFaceGerms f) g) = -term g := by
    have cancel := s.arc_boundary_cancel orient g.val (g.property.symm ▸ corners)
      (g.property.symm ▸ fx) (g.property.symm ▸ fy) (g.property.symm ▸ fz) xy yz zx
    change s.cyclicPoint sign (s.other g.val).vertex x y z = -s.cyclicPoint sign g.val.vertex x y z
    omega
  have zero : (∑ᶠ g : s.faceGerms f, term g) = 0 := by
    have reindex := finsum_comp_equiv (s.pairFaceGerms f) (f := term)
    simp_rw [pair, finsum_neg_distrib] at reindex
    omega
  have off {p : P} (outside : ¬ (s.edge p).Incidence f) : coeff p = 0 := by
    have no (u w : V × A) (fu : f.HasVertex u) (fw : f.HasVertex w) :
        s.pointCrossing sign p u w = 0 := by
      have absent : ¬ ((s.edge p).HasVertex u ∧ (s.edge p).HasVertex w ∧ u.1 ≠ w.1) :=
        fun h => outside (incidence_of_endpoints h.1 h.2.1 fu fw h.2.2)
      simp [pointCrossing,absent]
    simp [coeff,cyclicPoint,no _ _ fx fy,no _ _ fy fz,no _ _ fz fx]
  have total : (∑ᶠ p : P, coeff p) = 0 :=
    (s.finsum_eq_faceGerms (f := f) coeff (fun {p} h => off (p := p) h)).trans zero
  simpa only [coeff,cyclicPoint,finsum_add_distrib (Set.toFinite _) (Set.toFinite _),signedEdgeCrossing]
    using total

/-- The edge intersection of a finite cooriented normal pattern is an
integral cocycle on its voltage cover. -/
noncomputable def crossingCocycle {sign : P → V → ℤ} (orient : s.Coorientation sign) :
    v.IntegralCocycle A where
  value := s.signedEdgeCrossing sign
  triangle := by
    intro i j k face t
    by_cases ij : i = j
    · subst j
      simp [v.self,rightAct_one]
    by_cases jk : j = k
    · subst k
      simp
    by_cases ik : i = k
    · subst k
      simp [v.self,rightAct_one,s.signedEdgeCrossing_symm orient (i,t)
        (j,rightAct (v.value i j) t)]
    let cell : Cell K 3 := ⟨{i,j,k},face,by
      rw [Finset.card_insert_of_notMem (by simp [ij,ik]),Finset.card_pair jk]⟩
    let root : cell.val := ⟨i,by simp [cell]⟩
    let f := atSheet v cell root t
    have fx : f.HasVertex (i,t) := ⟨root.property,atSheet_root v cell root t⟩
    have fy : f.HasVertex (j,rightAct (v.value i j) t) := ⟨by simp [f,atSheet,cell],rfl⟩
    have fz : f.HasVertex (k,rightAct (v.value i k) t) := ⟨by simp [f,atSheet,cell],rfl⟩
    have cancel := s.signedEdgeCrossing_boundary orient rfl fx fy fz ij jk (Ne.symm ik)
    rw [s.signedEdgeCrossing_symm orient (i,t) (k,rightAct (v.value i k) t)] at cancel
    omega

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.signedEdgeCrossing_boundary
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.crossingCocycle
