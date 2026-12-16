import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitEdgesInCarriers

/-! A carrier hull embedded in a larger quotient retains the
decomposition and edge coverage of its intrinsic deck quotient. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {G L V : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem ambient_deck_quotient_keeps_pieces
    (H K : Subgroup G) (below : H≤K)
    (T U V' : Set (sites X o)) (left : U⊆T) (right : V'⊆T)
    (stable : ∀ h∈H, ∀ x∈T, h • x∈T)
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (embed : ∀ g∈K, ∀ x∈T, ∀ y∈T, (metric X o).d x (g • y)≤1 → g∈H) :
    letI := MulAction.compHom (sites X o) H.subtype
    letI := MulAction.compHom (sites X o) K.subtype
    let q := vertex (V := sites X o) H
    let z := vertex (V := sites X o) K
    q '' T=q '' U∪q '' V' → q '' U∩q '' V'=q '' (U∩V') →
    (∀ x∈T, ∀ y∈T, (developedGraph X o).Adj x y →
      (q x∈q '' U ∧ q y∈q '' U) ∨ (q x∈q '' V' ∧ q y∈q '' V')) →
      z '' T=z '' U∪z '' V' ∧ z '' U∩z '' V'=z '' (U∩V') ∧
      (∀ {x y}, x∈z '' T → y∈z '' T → ((developedGraph X o).map z).Adj x y →
        (x∈z '' U ∧ y∈z '' U) ∨ (x∈z '' V' ∧ y∈z '' V')) := by
  let _ := MulAction.compHom (sites X o) H.subtype
  let _ := MulAction.compHom (sites X o) K.subtype
  let q := vertex (V := sites X o) H
  let z := vertex (V := sites X o) K
  dsimp only
  intro cover seam edge
  have maps {x y : sites X o} (same : q x=q y) : z x=z y := by
    obtain ⟨h,move⟩ := Quotient.exact same
    exact Quotient.sound ⟨(⟨h.val,below h.property⟩ : K),move⟩
  have along (A : Set (sites X o)) {x : sites X o} (inside : q x∈q '' A) : z x∈z '' A := by
    obtain ⟨y,hy,read⟩ := inside
    exact ⟨y,hy,maps read⟩
  have isoK (k : K) (x y : sites X o) : (metric X o).d (k • x) (k • y)=(metric X o).d x y :=
    iso k.val x y
  refine ⟨Set.Subset.antisymm ?_ ?_,Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have here : q x∈q '' T := ⟨x,hx,rfl⟩
    rw [cover] at here
    exact here.elim (fun h => Or.inl (along U h)) (fun h => Or.inr (along V' h))
  · intro y hy
    exact hy.elim (fun h => Set.image_mono left h) (fun h => Set.image_mono right h)
  · rintro _ ⟨⟨a,ha,rfl⟩,b,hb,read⟩
    obtain ⟨k,move⟩ := Quotient.exact read
    change k.val • a=b at move
    have short : (metric X o).d b (k.val • a)≤1 := by rw [move,(metric X o).refl]; omega
    have inside := embed k.val k.property b (right hb) a (left ha) short
    have same : q b=q a := Quotient.sound ⟨(⟨k.val,inside⟩ : H),move⟩
    have both : q a∈q '' U∩q '' V' := ⟨⟨a,ha,rfl⟩,b,hb,same⟩
    rw [seam] at both
    exact along (U∩V') both
  · rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,a,hb,rfl⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ adjacent
    obtain ⟨v,_,vBase,av⟩ := lift_induced_orbit_edge X o isoK Set.univ
      (fun _ _ _ _ _ _ => Set.smul_set_univ ..) (Set.mem_univ _) (Set.mem_univ _) adjacent
    obtain ⟨k,move⟩ := Quotient.exact vBase
    change k.val • b=v at move
    have short : (metric X o).d a (k.val • b)≤1 := by rw [move]; exact Nat.le_of_eq av
    have kH := embed k.val k.property a ha b hb short
    have vT : v∈T := move ▸ stable k.val kH b hb
    rcases edge a ha v vT av with aU|aV
    · exact Or.inl ⟨along U aU.1,vBase ▸ along U aU.2⟩
    · exact Or.inr ⟨along V' aV.1,vBase ▸ along V' aV.2⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.ambient_deck_quotient_keeps_pieces
