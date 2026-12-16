import WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
import WNGraphPairFreeSplitting
import WNGraphPairRayPrefixes
import WellNestedWordProblem.RelativeSurfaceMaps.TreeRelativeProduct

namespace WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead
open Monoid
attribute [local instance] WNPlane.projectInstance
noncomputable section

variable (L R : Type) [Group L] [Group R]

private abbrev factors : Bool → Type
  | false => R
  | true => L
private instance (i : Bool) : Group (factors L R i) := by
  cases i
  · exact ‹Group R›
  · exact ‹Group L›
local notation "P" => Coprod L R
local notation "Q" => CoprodI (factors L R)

private def indexed : P →* Q :=
  Coprod.lift (CoprodI.of (M := factors L R) (i := true)) (CoprodI.of (M := factors L R) (i := false))

private def binary : Q →* P :=
  CoprodI.lift (fun
    | true => Coprod.inl
    | false => Coprod.inr)

private theorem indexed_bijective : Function.Bijective (indexed L R) := by
  have first : (binary L R).comp (indexed L R) = MonoidHom.id P := by
    apply Coprod.hom_ext
    · ext x
      change binary L R (indexed L R (Coprod.inl x)) = Coprod.inl x
      simp [indexed,binary]
    · ext x
      change binary L R (indexed L R (Coprod.inr x)) = Coprod.inr x
      simp [indexed,binary]
  have second : (indexed L R).comp (binary L R) = MonoidHom.id Q := by
    apply CoprodI.ext_hom
    intro i
    cases i <;> ext x <;> simp [indexed,binary]
  have left : Function.LeftInverse (binary L R) (indexed L R) := fun x => DFunLike.congr_fun first x
  have right : Function.RightInverse (binary L R) (indexed L R) := fun x => DFunLike.congr_fun second x
  exact ⟨left.injective,right.surjective⟩

private theorem factor_proper [Nontrivial L] [Nontrivial R] (i : Bool) :
    (CoprodI.of : factors L R i →* Q).range ≠ ⊤ := by
  intro full
  cases i
  · obtain ⟨x,non⟩ := exists_ne (1:L)
    have h : (CoprodI.of (i := true) x : Q) ∈ (CoprodI.of : factors L R false →* Q).range :=
      full.symm ▸ Subgroup.mem_top _
    obtain ⟨y,eq⟩ := h
    have image := congrArg (Coprod.fst.comp (binary L R)) eq
    exact non (by simpa [binary] using image.symm)
  · obtain ⟨x,non⟩ := exists_ne (1:R)
    have h : (CoprodI.of (i := false) x : Q) ∈ (CoprodI.of : factors L R true →* Q).range :=
      full.symm ▸ Subgroup.mem_top _
    obtain ⟨y,eq⟩ := h
    have image := congrArg (Coprod.snd.comp (binary L R)) eq
    exact non (by simpa [binary] using image.symm)

private theorem carried_fixed {g k : P}
    (carry : k⁻¹*g*k ∈ (Coprod.inl : L →* P).range ∨
      k⁻¹*g*k ∈ (Coprod.inr : R →* P).range) :
    ∃ v, (act (factors L R)).act (indexed L R g) v = v := by
  let A := act (factors L R)
  let c := indexed L R k
  have move (i : Bool) (h : indexed L R (k⁻¹*g*k) ∈ (CoprodI.of : factors L R i →* Q).range) :
      ∃ v, A.act (indexed L R g) v = v := by
    have fixed := (tip_stabilizer (factors L R) i _).mpr h
    have eq : indexed L R (k⁻¹*g*k) = c⁻¹ * indexed L R g * c := by simp [c]
    rw [eq] at fixed
    refine ⟨A.act c (tip (factors L R) i),?_⟩
    have fold : indexed L R g * c = c * (c⁻¹ * indexed L R g * c) := by group
    rw [←act_mul,fold,act_mul,fixed]
  rcases carry with ⟨x,hx⟩|⟨y,hy⟩
  · exact move true ⟨x,by rw [←hx]; simp [indexed]⟩
  · exact move false ⟨y,by rw [←hy]; simp [indexed]⟩

/-- An algebraic free product decomposition relative to the given
elements gives an actual nontrivial action on a tree with trivial
edge stabilizers and fixed vertices for all the given elements. -/
theorem rooted_model {K I : Type} [Group K] [Nontrivial L] [Nontrivial R]
    (e : K ≃* P) (z : I → K)
    (rel : ∀ i, ∃ k : P, k⁻¹ * e (z i) * k ∈ (Coprod.inl : L →* P).range ∨
      k⁻¹ * e (z i) * k ∈ (Coprod.inr : R →* P).range) :
    ∃ (U : Type) (t : Rooted U) (a : Action K U t),
      NoInversion a ∧ (¬ ∃ v, ∀ g : K, a.act g v = v) ∧
      (∀ f : Edge t, Subsingleton (Rim (a := a) f)) ∧
      ∀ i, ∃ v, a.act (z i) v = v := by
  let φ := (indexed L R).comp e.toMonoidHom
  have injective : Function.Injective φ := (indexed_bijective L R).1.comp e.injective
  have surjective : Function.Surjective φ := (indexed_bijective L R).2.comp e.surjective
  let base := act (factors L R)
  let induced : Action K (Vertex (factors L R)) (tree (factors L R)) := {
    act := fun g x => base.act (φ g) x
    unit := fun x => by change base.act (φ 1) x = x; rw [map_one,act_one]
    mul := fun g h x => by change base.act (φ (g*h)) x = _; rw [map_mul,act_mul]
    edge := fun g {_ _} ed => base.edge (φ g) ed }
  refine ⟨_,_,induced,?_,?_,?_,?_⟩
  · exact fun g => no_inversion (factors L R) (φ g)
  · rintro ⟨v,fix⟩
    apply no_global_fixed (factors L R) (factor_proper L R)
    refine ⟨v,fun g => ?_⟩
    obtain ⟨k,rfl⟩ := surjective g
    exact fix k
  · intro f
    have alone (g : Rim (a := induced) f) : g = 1 := by
      let old : Rim (a := base) f := ⟨φ g.val,g.property⟩
      let _ := trivial_edges (factors L R) f
      have eq : old = 1 := Subsingleton.elim _ _
      apply Subtype.ext
      change g.val = (1 : K)
      apply injective
      exact (congrArg (fun z : Rim (a := base) f => (z : Q)) eq).trans φ.map_one.symm
    exact ⟨fun x y => (alone x).trans (alone y).symm⟩
  · intro i
    obtain ⟨k,h⟩ := rel i
    exact carried_fixed L R h

theorem graph_pair_model {K E I : Type} [Group K] [DecidableEq E]
    (basis : K ≃* FreeGroup E) (z : I → K)
    (split : HasFreeSplitting (fun i => (basis (z i)).toWord)) :
    ∃ (U : Type) (t : Rooted U) (a : Action K U t),
      NoInversion a ∧ (¬ ∃ v, ∀ g : K, a.act g v = v) ∧
      (∀ f : Edge t, Subsingleton (Rim (a := a) f)) ∧
      ∀ i, ∃ v, a.act (z i) v = v := by
  obtain ⟨L,R,groupL,groupR,nonL,nonR,split,relative⟩ := split
  let _ := groupL
  let _ := groupR
  let _ := nonL
  let _ := nonR
  apply rooted_model L R (basis.trans split) z
  intro i
  have word : eval ((basis (z i)).toWord) = basis (z i) := by rw [←mk_eval,FreeGroup.mk_toWord]
  simpa only [MulEquiv.trans_apply,word] using relative i

/-- The geometric and algebraic notions of relative free splitting
coincide for a nonabelian free group, with the same marked elements. -/
theorem graph_pair_splitting_iff {K E I : Type} [Group K] [DecidableEq E]
    (basis : K ≃* FreeGroup E) (z : I → K) (nonabelian : ¬ IsMulCommutative K) :
    HasFreeSplitting (fun i => (basis (z i)).toWord) ↔
      ∃ (U : Type) (t : Rooted U) (a : Action K U t),
        NoInversion a ∧ (¬ ∃ v, ∀ g : K, a.act g v = v) ∧
        (∀ f : Edge t, Subsingleton (Rim (a := a) f)) ∧
        ∀ i, ∃ v, a.act (z i) v = v := by
  refine ⟨graph_pair_model basis z,?_⟩
  rintro ⟨U,t,a,no,moves,free,fixed⟩
  have edgeFree : EdgeFree a := by
    intro g f hg
    let s : Rim (a := a) f := ⟨g,congrArg Edge.src hg,congrArg Edge.dst hg⟩
    let _ := free f
    have eq : s = 1 := Subsingleton.elim _ _
    exact congrArg (fun x : Rim (a := a) f => (x : K)) eq
  obtain ⟨L,R,gl,gr,nl,nr,e,carry⟩ :=
    relative_binary_product (connectedDomain a) no edgeFree nonabelian moves z fixed
  refine ⟨L,R,gl,gr,nl,nr,basis.symm.trans e,fun i => ?_⟩
  have word : eval ((basis (z i)).toWord) = basis (z i) := by rw [←mk_eval,FreeGroup.mk_toWord]
  simpa only [MulEquiv.trans_apply,word,MulEquiv.symm_apply_apply] using carry i

#print axioms graph_pair_splitting_iff
#print axioms graph_pair_model
#print axioms rooted_model
end
end WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
