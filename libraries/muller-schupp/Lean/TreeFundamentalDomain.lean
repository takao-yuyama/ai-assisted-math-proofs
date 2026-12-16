import TreeVertexFibers

/-! Choose connected representatives of the vertex orbits by induction on
minimum height. A free action then gives an equivariant group coordinate
on every vertex. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V : Type} [GroupLaw G] {t : Rooted V}

abbrev Orbit (a : Action G V t) := Quotient a.orbit
def orbitOf (a : Action G V t) (v : V) : Orbit a := Quotient.mk a.orbit v

theorem orbit_act (a : Action G V t) (g : G) (v : V) : orbitOf a (a.act g v)=orbitOf a v :=
  (Quotient.sound (show a.orbit.r v (a.act g v) from ⟨g,rfl⟩)).symm

structure Domain (a : Action G V t) where
  point : Orbit a → V
  class_point : ∀ q, orbitOf a (point q)=q
  start : point (orbitOf a t.root)=t.root
  level : Orbit a → Nat
  link : ∀ q, q ≠ orbitOf a t.root → ∃ p, level p < level q ∧ t.Adj (point p) (point q)

private theorem min_height {X : Type} (val : X → Nat) (P : X → Prop) {u : X} (pu : P u) :
    ∃ x, P x ∧ ∀ z, P z → val x ≤ val z := by
  classical
  by_cases below : ∃ y, P y ∧ val y<val u
  · obtain ⟨y,hy,small⟩ := below
    exact min_height val P hy
  · exact ⟨u,pu,fun z hz => Nat.le_of_not_gt (fun h => below ⟨z,hz,h⟩)⟩
termination_by val u

private structure Step (a : Action G V t) (level : Orbit a → Nat) (q : Orbit a) where
  next : Orbit a
  lower : level next < level q
  extendRep : ∀ x, orbitOf a x=next → {y // orbitOf a y=q ∧ t.Adj x y}

private noncomputable def chooseRep (a : Action G V t) (level : Orbit a → Nat)
    (step : ∀ q, q≠orbitOf a t.root → Step a level q) (q : Orbit a) : {v // orbitOf a v=q} := by
  classical
  exact if eq : q=orbitOf a t.root then ⟨t.root,eq.symm⟩ else
    let e := step q eq
    let p := chooseRep a level step e.next
    let v := e.extendRep p.val p.property
    ⟨v.val,v.property.1⟩
termination_by level q
decreasing_by exact (step q eq).lower

noncomputable def connectedDomain (a : Action G V t) : Domain a := by
  classical
  have best (q : Orbit a) : ∃ v, orbitOf a v=q ∧
      ∀ x, orbitOf a x=q → t.height v≤t.height x := by
    obtain ⟨u,hu⟩ := Quotient.exists_rep q
    exact min_height t.height (fun x => orbitOf a x=q) hu
  let v (q : Orbit a) := Classical.choose (best q)
  let level (q : Orbit a) := t.height (v q)
  have spec (q : Orbit a) := Classical.choose_spec (best q)
  let next (q : Orbit a) := orbitOf a (t.parent (v q))
  have step (q : Orbit a) (ne : q≠orbitOf a t.root) : Step a level q := by
    have notRoot : v q≠t.root := by intro eq; exact ne ((spec q).1.symm.trans (congrArg (orbitOf a) eq))
    have lower : level (next q)<level q := by
      have val := (spec (next q)).2 (t.parent (v q)) rfl
      change t.height (v (next q)) ≤ t.height (t.parent (v q)) at val
      have one := t.lower (v q) notRoot
      change t.height (v (next q)) < t.height (v q)
      omega
    refine ⟨next q,lower,?_⟩
    intro point hp
    have can : ∃ g, a.act g (t.parent (v q))=point := Quotient.exact hp.symm
    let g := Classical.choose can
    have hits : a.act g (t.parent (v q))=point := Classical.choose_spec can
    exact ⟨a.act g (v q),(orbit_act a g _).trans (spec q).1,
      hits ▸ a.edge g (show t.Adj (t.parent (v q)) (v q) from Or.inr ⟨notRoot,rfl⟩)⟩
  refine ⟨fun q => (chooseRep a level step q).val,fun q => (chooseRep a level step q).property,
    ?_,level,?_⟩
  · rw [chooseRep]; simp
  · intro q ne
    let e := step q ne
    refine ⟨e.next,e.lower,?_⟩
    let p := chooseRep a level step e.next
    have adj := (e.extendRep p.val p.property).property.2
    conv => rhs; rw [chooseRep]
    simpa only [dite_eq_right ne] using adj

variable {a : Action G V t} (d : Domain a)

theorem locate (v : V) : ∃ g, a.act g (d.point (orbitOf a v))=v :=
  Quotient.exact (d.class_point _)

noncomputable def coordinate (v : V) : G := Classical.choose (locate d v)

theorem located (v : V) : a.act (coordinate d v) (d.point (orbitOf a v))=v := Classical.choose_spec (locate d v)

theorem action_injective (free : VertexFree a) {g h : G} {v : V} (same : a.act g v=a.act h v) : g=h := by
  have e := congrArg (a.act (ι h)) same
  rw [← a.mul,← a.mul,GroupLaw.inv_mul,a.unit] at e
  have f := congrArg (GroupLaw.mul h) (free _ v e)
  simpa [← GroupLaw.assoc] using f

theorem coordinate_act (free : VertexFree a) (g : G) (v : V) : coordinate d (a.act g v)=g⋆coordinate d v := by
  apply action_injective free (v := d.point (orbitOf a v))
  have eq := located d (a.act g v)
  rw [orbit_act] at eq
  rw [eq,a.mul,located]

theorem coordinate_point (free : VertexFree a) (q : Orbit a) : coordinate d (d.point q)=𝟙 := by
  apply action_injective free (v := d.point q)
  have eq := located d (d.point q)
  rw [d.class_point] at eq
  rwa [a.unit]

end MullerSchupp.GroupTree
