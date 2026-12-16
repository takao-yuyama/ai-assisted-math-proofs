import WellNestedWordProblem.CubicalGeometry.FillingPeripheralProducts

/-! A bounded ordinary element projecting into a peripheral image
already belongs to the original peripheral subgroup. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

theorem peripheral_preimage [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃D : Nat,∀k,∀{N : (i : I) → Subgroup (P i)},(∀i,(N i).Normal) → Deep m N (D*(6+(k+1))) →
    ∀{A : Type} [Group A] (π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
    ∀(i:I) (g:G),m.norm.len g≤k → π g∈(P i).map π → g∈P i := by
  classical
  obtain ⟨D,products⟩ := bounded_products C Q hyp qc am
  refine ⟨D,?_⟩
  intro k N norm deep A _ π ker i g length image
  obtain ⟨p,hp,same⟩ := image
  let w : List (Letter P) := [.ordinary g,.peripheral i ⟨p⁻¹,(P i).inv_mem hp⟩]
  have killed : read w∈Subgroup.normalClosure (relations P N) := by
    rw [←ker,MonoidHom.mem_ker]
    simp [w,read,Letter.value,map_mul,←same]
  obtain ⟨v,code,closed⟩ := products (k+1) norm deep w (by simpa [w,slotCost] using (Nat.add_le_add_right length 1)) killed
  obtain ⟨a,t,rfl,ca,ct⟩ := List.map_eq_cons_iff.mp code
  obtain ⟨b,s,rfl,cb,cs⟩ := List.map_eq_cons_iff.mp ct
  obtain rfl : s=[] := List.map_eq_nil_iff.mp cs
  cases a with
  | peripheral => contradiction
  | ordinary h =>
    have eq : h=g := Sum.inl.inj ca
    subst h
    cases b with
    | ordinary => contradiction
    | peripheral j q =>
      have idx : j=i := congrArg Sigma.fst (Sum.inr.inj cb)
      subst j
      have val : g*q.val=1 := by simpa [read,Letter.value] using closed
      exact (eq_inv_of_mul_eq_one_left val) ▸ (P i).inv_mem q.property

#print axioms peripheral_preimage
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
