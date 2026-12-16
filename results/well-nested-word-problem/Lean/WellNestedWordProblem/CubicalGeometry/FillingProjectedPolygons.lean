import WellNestedWordProblem.CubicalGeometry.FillingPolygonLift
import WellNestedWordProblem.CubicalGeometry.FillingImageMetric

/-! Lift a closed polygon of shortest words in the finite quotient
alphabet, retaining the projection of every letter of every side. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G J T I : Type} [GroupLaw G] [GroupLaw J] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

theorem split_projection (π : G→*J) (r : List (List J)) (w : List (Letter P)) (match_ : projected π w=r.flatten) :
    ∃W : List (List (Letter P)), W.flatten=w ∧ W.map (projected π)=r := by
  induction r generalizing w with
  | nil =>
    have empty := congrArg List.length match_
    simp [projected] at empty
    exact ⟨[],empty.symm,rfl⟩
  | cons a r ih =>
    change projected π w=a++r.flatten at match_
    have left : projected π (w.take a.length)=a := by
      simpa only [projected,List.map_take,List.take_left] using congrArg (List.take a.length) match_
    have right : projected π (w.drop a.length)=r.flatten := by
      simpa only [projected,List.map_drop,List.drop_left] using congrArg (List.drop a.length) match_
    obtain ⟨S,fs,ps⟩ := ih _ right
    exact ⟨w.take a.length::S,by simp [fs],by simp [left,ps]⟩

theorem straight_lift (π : G→*J) (v : Marking (Subtype.val : generators m P π → J))
    (w : List (Letter P)) (small : ∀a∈w,Small m a) (short : v.norm.len (projected π w).prod=(projected π w).length) :
    Straight m w := by
  have contract := image_contract m P π v 1 (read w)
  have bot : v.norm.len (π (read w))≤cutLength m P (read w) := by
    change v.norm.len ((π 1)⁻¹*π (read w))≤_ at contract
    simpa only [map_one,inv_one,one_mul,cutLength] using contract
  have top := word_length_bound (1:G) w small
  rw [one_mul] at top
  rw [projected_prod] at short
  simp only [projected,List.length_map] at short
  exact ⟨small,Nat.le_antisymm top (short ▸ bot)⟩

theorem lift_projected [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ {J : Type} [GroupLaw J] {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
    ∀ (π : G→*J), π.ker=Subgroup.normalClosure (relations P N) →
    ∀ (v : Marking (Subtype.val : generators m P π → J)) (S : List (List (generators m P π))),
      Deep m N (D*(6+S.length)) → (∀r∈S, v.norm.len (r.map Subtype.val).prod=r.length) →
      (S.flatten.map Subtype.val).prod=1 →
      ∃W : List (List (Letter P)), read W.flatten=1 ∧ W.map (projected π)=S.map (List.map Subtype.val) ∧
        ∀a∈W.flatten,Small m a := by
  classical
  obtain ⟨D,lift_⟩ := lift_polygon C Q hyp qc am
  refine ⟨D,?_⟩
  intro J _ N normal π ker v S deep short closed
  let U : List (List J) := S.map (List.map Subtype.val)
  have flat : U.flatten=S.flatten.map Subtype.val := by simp [U,List.map_flatten]
  let A (w : List (Letter P)) := projected π w=U.flatten ∧ ∀a∈w,Small m a
  have sides (w) (h : A w) : ∃ W : List (List (Letter P)), W.flatten=w ∧ W.length≤S.length ∧ ∀a∈W,Straight m a := by
    obtain ⟨W,fs,ps⟩ := split_projection π U w h.1
    refine ⟨W,fs,by simpa [U] using (congrArg List.length ps).le,?_⟩
    intro a ha
    have memU := ps ▸ List.mem_map_of_mem (f:=projected π) ha
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (show projected π a∈S.map (List.map Subtype.val) from memU)
    apply straight_lift π v a (fun t ht => h.2 t (fs ▸ List.mem_flatten.mpr ⟨a,ha,ht⟩))
    simpa only [←eq,List.length_map] using short r hr
  have stable (l r : List (Letter P)) (i : I) (h k : P i) (rel : k*h⁻¹∈N i)
      (old : A (l++.peripheral i h::r)) : A (l++.peripheral i k::r) := by
    have killed : (k:G)*(h:G)⁻¹∈π.ker := ker ▸ Subgroup.subset_normalClosure ⟨i,⟨k*h⁻¹,rel⟩,rfl⟩
    change π ((k:G)*(h:G)⁻¹)=1 at killed
    rw [map_mul,map_inv] at killed
    have same := mul_inv_eq_one.mp killed
    refine ⟨?_,?_⟩
    · simpa only [projected,List.map_append,List.map_cons,Letter.value,same] using old.1
    · intro e mem
      rcases List.mem_append.mp mem with hl|rest
      · exact old.2 e (List.mem_append_left _ hl)
      · rcases List.mem_cons.mp rest with rfl|hr
        · trivial
        · exact old.2 e (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  obtain ⟨w,word,small⟩ := lift_alphabet m P π S.flatten
  have killed : read w∈Subgroup.normalClosure (relations P N) := by
    rw [←ker]; change π (read w)=1; rw [←projected_prod,word,closed]
  obtain ⟨w',good,done_⟩ := lift_ S.length normal deep A sides stable ⟨w,⟨word.trans flat.symm,small⟩,killed⟩
  obtain ⟨W,fs,ps⟩ := split_projection π U w' good.1
  exact ⟨W,fs ▸ done_,ps,fs ▸ good.2⟩

#print axioms lift_projected
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
