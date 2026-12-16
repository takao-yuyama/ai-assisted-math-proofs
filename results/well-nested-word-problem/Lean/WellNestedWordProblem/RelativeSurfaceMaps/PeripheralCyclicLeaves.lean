import WellNestedWordProblem.RelativeSurfaceMaps.MarkedFixedSites
import WellNestedWordProblem.RelativeSurfaceMaps.AttachMarkedLeaves
import WellNestedWordProblem.RelativeSurfaceMaps.CyclicNormalizers

/-! A marked element with no existing fixed cyclic vertex supplies
a leaf indexed by its maximal cyclic subgroup. Conjugate markings
in the same cyclic subgroup share an actual leaf. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open scoped Pointwise
attribute [local instance] WNPlane.projectInstance

variable {G V I : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a) (mark : I → G)

abbrev Cyclic (x : G) := Subgroup.centralizer ({x} : Set G)

/-- The original markings without a fixed cyclic vertex. -/
def Missing := {i : I // ∀ v, A.side (orbitOf a v) = false → a.act (mark i) v ≠ v}

/-- All translates of the cyclic leaf subgroups for these markings. -/
def MarkedLeaf := {H : Subgroup G // ∃ (i : A.Missing mark) (g : G),
    H = ConjAct.toConjAct g • Cyclic (mark i.val)}

instance markedLeafAction : MulAction G (A.MarkedLeaf mark) where
  smul g h := ⟨ConjAct.toConjAct g • h.val,by
    obtain ⟨i,k,eq⟩ := h.property
    refine ⟨i,g*k,?_⟩
    rw [eq]
    exact (mul_smul (ConjAct.toConjAct g) (ConjAct.toConjAct k) _).symm⟩
  one_smul h := Subtype.ext (one_smul (ConjAct G) h.val)
  mul_smul g k h := Subtype.ext (mul_smul (ConjAct.toConjAct g) (ConjAct.toConjAct k) h.val)

def leafOfMark (i : A.Missing mark) : A.MarkedLeaf mark :=
  ⟨Cyclic (mark i.val),⟨i,1,(one_smul (ConjAct G) _).symm⟩⟩

theorem leaf_orbit (h : A.MarkedLeaf mark) :
    ∃ (i : A.Missing mark) (g : G), g • A.leafOfMark mark i = h := by
  obtain ⟨i,g,eq⟩ := h.property
  exact ⟨i,g,Subtype.ext eq.symm⟩

private theorem translate_fixed_iff {x g : G} {v : V} :
    a.act ((MulAut.conj g) x) (a.act g v) = a.act g v ↔ a.act x v = v := by
  change a.act (g*x*g⁻¹) (a.act g v) = a.act g v ↔ _
  rw [←act_mul,mul_assoc (g * x),inv_mul_cancel,mul_one,act_mul]
  constructor
  · intro h
    have undo (w : V) : a.act g⁻¹ (a.act g w) = w := by
      rw [←act_mul,inv_mul_cancel,act_one]
    simpa only [undo] using congrArg (a.act g⁻¹) h
  · exact congrArg (a.act g)

private theorem translated_fixed_site (fixed : ∀ i, ∃ v, a.act (mark i) v = v)
    (h : A.MarkedLeaf mark) :
    ∃ x : G, h.val = Cyclic x ∧ (∃ v, a.act x v = v) ∧
      (∀ v, A.side (orbitOf a v) = false → a.act x v ≠ v) := by
  obtain ⟨i,g,eq⟩ := h.property
  let x := (MulAut.conj g) (mark i.val)
  obtain ⟨v,here⟩ := fixed i.val
  refine ⟨x,eq.trans (centralizer_conj g (mark i.val)),⟨a.act g v,translate_fixed_iff.mpr here⟩,?_⟩
  intro w center atW
  let y := a.act g⁻¹ w
  have back : a.act g y = w := by change a.act g (a.act g⁻¹ w) = w; rw [←act_mul,mul_inv_cancel,act_one]
  have side : A.side (orbitOf a y) = false := by simpa only [y,orbit_act] using center
  exact i.property y side (translate_fixed_iff.mp (back.symm ▸ atW))

theorem leaf_fixed_site (fixed : ∀ i, ∃ v, a.act (mark i) v = v)
    (h : A.MarkedLeaf mark) :
    ∃! v, ∀ x ∈ h.val, a.act x v = v := by
  obtain ⟨x,eq,⟨v,atV⟩,missing⟩ := A.translated_fixed_site mark fixed h
  have belongs : x ∈ h.val := eq.symm ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl
  refine ⟨v,?_,fun w here => A.only_fixed_without_center atV missing w (here x belongs)⟩
  intro g hg
  have member : g ∈ Cyclic x := by rwa [← eq]
  have comm : Commute g x := Subgroup.mem_centralizer_singleton_iff.mp member
  exact A.fixes_only_vertex_of_commute comm.symm atV missing

noncomputable def leafSite (fixed : ∀ i, ∃ v, a.act (mark i) v = v) (h : A.MarkedLeaf mark) : V :=
  (A.leaf_fixed_site mark fixed h).exists.choose

theorem leafSite_compatible (fixed : ∀ i, ∃ v, a.act (mark i) v = v) (g : G) (h : A.MarkedLeaf mark) :
    A.leafSite mark fixed (g • h) = a.act g (A.leafSite mark fixed h) := by
  apply ExistsUnique.unique (A.leaf_fixed_site mark fixed (g • h))
    (A.leaf_fixed_site mark fixed (g • h)).exists.choose_spec
  intro k hk
  obtain ⟨u,hu,rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists ..).mp hk
  exact translate_fixed_iff.mpr ((A.leaf_fixed_site mark fixed h).exists.choose_spec u hu)

theorem leaf_stabilizer (live : ∀ i, mark i ≠ 1)
    (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Cyclic x)) (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (p : A.MarkedLeaf mark) : MulAction.stabilizer G p = p.val := by
  ext g
  change g • p = p ↔ g ∈ p.val
  constructor
  · intro h
    have eq := congrArg Subtype.val h
    change p.val.map (MulAut.conj g).toMonoidHom = p.val at eq
    obtain ⟨i,k,form⟩ := p.property
    have reads := form.trans (centralizer_conj k (mark i.val))
    rw [reads] at eq ⊢
    have active : (MulAut.conj k) (mark i.val) ≠ 1 := by
      intro gone
      exact live i.val ((MulAut.conj k).injective (gone.trans ((MulAut.conj k).map_one).symm))
    exact mem_of_normalizes_centralizer cyclic tf active g eq
  · intro h
    apply Subtype.ext
    change p.val.map (MulAut.conj g).toMonoidHom = p.val
    ext k
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact p.val.mul_mem (p.val.mul_mem h hu) (p.val.inv_mem h)
    · intro hk
      refine ⟨g⁻¹ * k * g,p.val.mul_mem (p.val.mul_mem (p.val.inv_mem h) hk) h,?_⟩
      simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
      group

/-- A new leaf is attached at an old noncyclic vertex. -/
theorem leafSite_side (fixed : ∀ i, ∃ v, a.act (mark i) v = v) (p : A.MarkedLeaf mark) :
    A.side (orbitOf a (A.leafSite mark fixed p)) = true := by
  obtain ⟨x,eq,_,missing⟩ := A.translated_fixed_site mark fixed p
  have belongs : x ∈ p.val := by
    rw [eq]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl x)
  have here := (A.leaf_fixed_site mark fixed p).exists.choose_spec x belongs
  cases side : A.side (orbitOf a (A.leafSite mark fixed p))
  · exact (missing _ side here).elim
  · rfl

theorem leaf_eq_centralizer (live : ∀ i, mark i ≠ 1)
    (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Cyclic x))
    (p : A.MarkedLeaf mark) {g : G} (gLive : g ≠ 1) (mem : g ∈ p.val) :
    p.val = Cyclic g := by
  obtain ⟨i,k,eq⟩ := p.property
  have reads := eq.trans (centralizer_conj k (mark i.val))
  let x := (MulAut.conj k) (mark i.val)
  have xLive : x ≠ 1 := fun h => live i.val ((MulAut.conj k).injective (h.trans (map_one _).symm))
  rw [reads] at mem ⊢
  exact same_centralizer cyclic xLive gLive (Subgroup.mem_centralizer_singleton_iff.mp mem).symm

theorem leaf_avoids_old_center (fixed : ∀ i, ∃ v, a.act (mark i) v = v)
    (distinct : A.DistinctCenters) (p : A.MarkedLeaf mark) {g : G} (live : g ≠ 1)
    (mem : g ∈ p.val) {v : V} (side : A.side (orbitOf a v) = false) :
    a.act g v ≠ v := by
  intro here
  obtain ⟨x,eq,_,missing⟩ := A.translated_fixed_site mark fixed p
  rw [eq] at mem
  have comm : Commute g x := Subgroup.mem_centralizer_singleton_iff.mp mem
  exact missing v side (A.fixes_center_of_commute distinct live comm side here)

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.leafSite_compatible
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.leaf_stabilizer
