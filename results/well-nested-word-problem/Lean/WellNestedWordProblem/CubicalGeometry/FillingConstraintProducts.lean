import WellNestedWordProblem.CubicalGeometry.FillingWordPartitions

/-! Simultaneous solutions for constraints on individual group
factors, by reselecting geodesic spellings after each absorbed hole.
The original product can have infinite factors and a finite bound on
the number of geodesic sides. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I A : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}
  {N : (i:I)→Subgroup (P i)}

def PreparedFactor (m : Marking ev) (N : (i:I)→Subgroup (P i)) (U : Set G) (n : Nat) (w : List (Letter P)) : Prop :=
  read w∈U ∧ (∃W : List (List (Letter P)),W.flatten=w ∧ W.length≤n ∧ ∀v∈W,Straight m v) ∧
  ∀l r i (h k : P i),w=l++.peripheral i h::r → k*h⁻¹∈N i → read (l++.peripheral i k::r)∈U

private theorem initial_values (U : A→Set G) {s : List A} {v : List G} (h : List.Forall₂ (fun a g => g∈U a) s v) :
    ∃w : List (Letter P), Partition (fun a u => read u∈U a) s w ∧ read w=v.prod := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons a g _ _ yes _ ih =>
    obtain ⟨w,parts,eq⟩ := ih
    let c : List (Letter P) := [.ordinary g]
    have val : read c=g := by simp [c,Letter.value]
    exact ⟨c++w,.cons (val ▸ yes) parts,by simp [val,eq]⟩

private theorem actual_values (U : A→Set G) {s : List A} {w : List (Letter P)}
    (parts : Partition (fun a u => read u∈U a) s w) :
    ∃v : List G,List.Forall₂ (fun a g => g∈U a) s v ∧ v.prod=read w := by
  induction parts with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons a s u w first _ ih =>
    obtain ⟨v,good,eq⟩ := ih
    exact ⟨read u::v,.cons first good,by simp [eq]⟩

theorem constraint_products [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃D : Nat,∀n,∀{N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N (D*(6+n)) →
    ∀(U : A→Set G) (cost : A→Nat),
      (∀a g,g∈U a → ∃w : List (Letter P),read w=g ∧ PreparedFactor m N (U a) (cost a) w) →
      ∀(s : List A),(s.map cost).sum≤n → ∀v : List G, List.Forall₂ (fun a g => g∈U a) s v →
      v.prod∈Subgroup.normalClosure (relations P N) → ∃z : List G,List.Forall₂ (fun a g => g∈U a) s z ∧ z.prod=1 := by
  obtain ⟨D,lift_⟩ := lift_prepared_polygon C Q hyp qc am
  refine ⟨D,?_⟩
  intro n N normal deep U cost spell s short v feasible killed
  let R (a : A) (w : List (Letter P)) := read w∈U a
  let S (a : A) := PreparedFactor m N (U a) (cost a)
  have weak (a w) (ok : S a w) : R a w := ok.1
  obtain ⟨w,parts,val⟩ := initial_values (P:=P) U feasible
  obtain ⟨y,hy,closed⟩ := lift_ n normal deep (Partition R s) (Partition S s) (by
    intro w hw
    obtain ⟨t,good,eq⟩ := hw.rewrite (S:=S) (by
      intro a u ok
      obtain ⟨z,rep,p⟩ := spell a (read u) ok
      exact ⟨z,p,rep⟩)
    exact ⟨t,good.mono weak,good,eq⟩) (by
    intro w good
    obtain ⟨v,eq,count,straight⟩ := good.split_cost cost (Straight m) (fun _ _ p => p.2.1)
    exact ⟨v,eq,count.trans short,straight⟩) (by
    intro l r i h k change_ prepared _
    exact prepared.edit weak _ _ (fun a l' r' ok => ok.2.2 l' r' i h k rfl change_) l r rfl)
    ⟨w,parts,val ▸ killed⟩
  obtain ⟨z,ok,eq⟩ := actual_values U hy
  exact ⟨z,ok,eq.trans closed⟩

#print axioms constraint_products
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
