import WellNestedWordProblem.MalnormalSpecialQuotients.GeneratedSubgroupCore
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCosetVisibility
import WellNestedWordProblem.MalnormalSpecialQuotients.SeparationByExactCoreObservations

/-! Paths in an invariant subgroup core supply exactly the
visible paths required by the finite-sheet separation theorem.
The auxiliary regular coordinate may be any group action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}
variable (H : Subgroup G) (U : Set V)
variable (stable : ∀ (h : H) x,h.val • x∈U↔x∈U)
variable (moves : ∀ (g : G) {v w : V},X.Adj v w→X.Adj (g • v) (g • w))

include stable moves in
theorem visible_path_from_core (connected : (X.induce U).Preconnected)
    (a : V) (inside : a∈U) (g : G) (there : g⁻¹ • a∈U) :
    ∃ p : X.Walk a (g • a),∀ v∈p.support,coreCosetVisible H U v (QuotientGroup.mk g) := by
  obtain ⟨p⟩ := connected ⟨g⁻¹ • a,there⟩ ⟨a,inside⟩
  let f : (X.induce U)→g X := ⟨fun x=>g • x.val,fun {_ _} edge=>moves g edge⟩
  let q : X.Walk a (g • a) := (p.map f).copy (smul_inv_smul g a) rfl
  refine ⟨q,?_⟩
  intro v hit
  change v∈((p.map f).copy (smul_inv_smul g a) rfl).support at hit
  rw [Walk.support_copy,Walk.support_map,List.mem_map] at hit
  obtain ⟨x,_,rfl⟩ := hit
  apply (core_coset_visibility_at_mk H U stable g (f x)).mpr
  change g⁻¹ • (g • x.val)∈U
  rw [inv_smul_smul]
  exact x.property

variable {Q P : Type} [MulAction G Q] [Finite P]

include stable moves in
theorem separate_subgroup_from_visible_core_sheets
    (tree : X.IsTree) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ v w,X.Adj v w→Cross G a b v w)
    (act : G→V→Equiv.Perm P) (identity : ∀ v,act 1 v=1)
    (product : ∀ g h v,act (g*h) v=act g (h • v)*act h v)
    (same : ∀ (g : edgeGroup G a b),act g.val a=1↔act g.val b=1)
    (freeA : ∀ (g : edgeGroup G a b) x,act g.val a x=x→act g.val a=1)
    (freeB : ∀ (g : edgeGroup G a b) x,act g.val b x=x→act g.val b=1)
    (obs : V→((G⧸H)×Q)→P)
    (natural : ∀ (g : G) v (z : (G⧸H)×Q),coreCosetVisible H U v z.1 →
      obs (g • v) (g • z)=act g v (obs v z))
    (reflect : ∀ (z z' : (G⧸H)×Q),
      coreCosetVisible H U a z.1 → coreCosetVisible H U b z.1 →
      coreCosetVisible H U a z'.1 → coreCosetVisible H U b z'.1 →
      (obs b z=obs b z'↔obs a z=obs a z'))
    (connected : (X.induce U).Preconnected)
    (inA : a∈U) (g : G) (there : g⁻¹ • a∈U) (q : Q)
    (different : ∀ h∈H,obs a (QuotientGroup.mk g,g • q)≠obs a (QuotientGroup.mk 1,h • q)) :
    ∃ N : FiniteIndexNormalSubgroup G,SeparateIn N (H : Set G) g := by
  let visible (v : V) (z : (G⧸H)×Q) := coreCosetVisible H U v z.1
  let c : (G⧸H)×Q := (QuotientGroup.mk 1,q)
  have start : visible a c :=
    (core_coset_visibility_at_mk H U stable (1 : G) a).mpr (by simpa only [inv_one,one_smul] using inA)
  have move (k : G) : (k • c).1=(QuotientGroup.mk k : G⧸H) := by
    change (QuotientGroup.mk (k*1) : G⧸H)=QuotientGroup.mk k
    rw [mul_one]
  have along (k : G) (atK : k⁻¹ • a∈U) :
      ∃ p : X.Walk a (k • a),∀ v∈p.support,visible v (k • c) := by
    obtain ⟨p,read⟩ := visible_path_from_core H U stable moves connected a inA k atK
    refine ⟨p,fun v hv=>?_⟩
    change coreCosetVisible H U v (k • c).1
    rw [move k]
    exact read v hv
  have loop (k : G) (hk : k∈H) :
      ∃ p : X.Walk a (k • a),∀ v∈p.support,visible v (k • c) :=
    along k ((stable (⟨k,hk⟩ : H)⁻¹ a).mpr inA)
  obtain ⟨path,seen⟩ := along g there
  apply separate_subgroup_from_exact_regular_core_observations tree moves safe edge one act identity product
    same freeA freeB visible obs (fun k v z=>core_coset_visibility_equivariant H U stable k v z.1)
    natural reflect H g c start loop path seen
  intro h hh
  have hg : g • c=(QuotientGroup.mk g,g • q) := Prod.ext (move g) rfl
  have eh : (QuotientGroup.mk h : G⧸H)=QuotientGroup.mk 1 := QuotientGroup.eq.mpr
    (by rw [mul_one]; exact H.inv_mem hh)
  have he : h • c=(QuotientGroup.mk 1,h • q) := Prod.ext ((move h).trans eh) rfl
  rw [hg,he]
  exact different h hh

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.separate_subgroup_from_visible_core_sheets
