import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.GroupAction.Defs

/-! If a group action identifies no distinct link directions within
three steps, every clique in the orbit link lifts to a clique in the
original link. The lifts of its directions are unique after fixing
one direction. -/
namespace WellNestedWordProblem.CubicalGeometry.LinkOrbit
variable {V H : Type} [Group H] [MulAction H V]

abbrev Orbit (H V : Type) [Group H] [MulAction H V] := Quotient (MulAction.orbitRel H V)

def Edge (H : Type) [Group H] [MulAction H V] (E : SimpleGraph V) (a b : Orbit H V) :=
  ∃x y : V, (⟦x⟧ : Orbit H V)=a ∧ (⟦y⟧ : Orbit H V)=b ∧ E.Adj x y

def ShortInjective (H : Type) [Group H] [MulAction H V] (E : SimpleGraph V) (n : Nat) :=
  ∀x y : V, (⟦x⟧ : Orbit H V)=⟦y⟧ → ∀p : E.Walk x y, p.length≤n → x=y

def Near (E : SimpleGraph V) (x y : V) := x=y ∨ E.Adj x y

theorem Near.path {E : SimpleGraph V} {x y : V} (h : Near E x y) : ∃p : E.Walk x y,p.length≤1 := by
  rcases h with rfl|e
  · exact ⟨.nil,by simp⟩
  · exact ⟨e.toWalk,by simp⟩

theorem lift_edge (E : SimpleGraph V) (move : ∀(g:H) {x y},E.Adj x y → E.Adj (g•x) (g•y))
    (x : V) (v : Orbit H V) (e : Edge H E ⟦x⟧ v) : ∃y : V,⟦y⟧=v ∧ E.Adj x y := by
  obtain ⟨b,c,same,ec,bc⟩ := e
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact same.symm))
  refine ⟨g•c,?_,hg ▸ move g bc⟩
  exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))).trans ec

theorem near_unique (E : SimpleGraph V) (safe : ShortInjective H E 3) {x a b : V}
    (ha : Near E x a) (hb : Near E x b) (eq : (⟦a⟧ : Orbit H V)=⟦b⟧) : a=b := by
  obtain ⟨pa,la⟩ := ha.path
  obtain ⟨pb,lb⟩ := hb.path
  apply safe a b eq (pa.reverse.append pb)
  simp; omega

theorem lift_clique (E : SimpleGraph V) (move : ∀(g:H) {x y},E.Adj x y → E.Adj (g•x) (g•y))
    (safe : ShortInjective H E 3) (A : Finset (Orbit H V)) (x : V) (hx : ⟦x⟧∈A)
    (clique : ∀a∈A,∀b∈A,a≠b → Edge H E a b) :
    ∃f : A→V, (∀u, (⟦f u⟧ : Orbit H V)=u.val ∧ Near E x (f u)) ∧ ∀u v,u≠v → E.Adj (f u) (f v) := by
  classical
  have single (u : A) : ∃y : V,(⟦y⟧ : Orbit H V)=u.val ∧ Near E x y := by
    by_cases e : (⟦x⟧ : Orbit H V)=u.val
    · exact ⟨x,e,Or.inl rfl⟩
    · obtain ⟨y,hy,edge⟩ := lift_edge E move x _ (clique _ hx _ u.property e)
      exact ⟨y,hy,Or.inr edge⟩
  choose f hf using single
  refine ⟨f,hf,?_⟩
  intro u v ne
  have edge := clique u.val u.property v.val v.property (fun e => ne (Subtype.ext e))
  obtain ⟨b,proj,ub⟩ := lift_edge E move (f u) v.val ((hf u).1.symm ▸ edge)
  have eq : (⟦f v⟧ : Orbit H V)=⟦b⟧ := (hf v).1.trans proj.symm
  obtain ⟨p,lp⟩ := (hf v).2.path
  obtain ⟨q,lq⟩ := (hf u).2.path
  have same := safe (f v) b eq ((p.reverse.append q).append ub.toWalk) (by simp; omega)
  exact same.symm ▸ ub

#print axioms lift_clique
end WellNestedWordProblem.CubicalGeometry.LinkOrbit
