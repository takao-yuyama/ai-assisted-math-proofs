import WNGeometryItineraries
import WNPlaneCommensurator
import WNPowerRays

/-! Direction transport by a fixed word of constants and parameter powers is
Presburger-definable. An unbounded sequence of transport times contains an
entire arithmetic progression. -/
namespace WNPlane.DirectionTimes
open WellNestedMCFG WellNestedWordProblem.Geometry.Itineraries
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.ParentCosets (pow Related UpToInv conj)
attribute [local instance] WNPlane.projectInstance
variable {G T I : Type} [Group G]

private def atSlot (j : I) : (I→ℕ) →+ ℕ where
  toFun v := v j
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem positive [Finite I] (j : I) : IsSemilinearSet {v : I→ℕ | 0<v j} := by
  have h := ((IsLinearSet.singleton (0:ℕ)).isSemilinearSet.preimage (atSlot j)).compl
  convert h using 1
  ext v; change 0<v j ↔ ¬v j=0; omega

private theorem exact_set [Finite I] {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (u : List (Atom G I)) (a b : G) :
    IsSemilinearSet {v : I→ℕ | ∃ p q : ℕ, 0<p ∧ 0<q ∧ a^p*read (val v) u=read (val v) u*b^q} := by
  let D := I⊕Fin 2
  let l := u.map (liftAtom (Sum.inl : I→D))
  let p : D := .inr 0
  let q : D := .inr 1
  have eq := equality m wp (Atom.power a p ::l) (l++[Atom.power b q])
  have ext := (((positive p).inter (positive q)).inter eq).proj
  convert ext using 1
  ext v
  change _ ↔ ∃ z : Fin 2→ℕ, (0<z 0 ∧ 0<z 1) ∧ read (val (Sum.elim v z)) _=read (val (Sum.elim v z)) _
  have normalize (z : Fin 2→ℕ) :
      read (val (Sum.elim v z)) (Atom.power a p ::l)=read (val (Sum.elim v z)) (l++[Atom.power b q]) ↔
      a^(z 0)*read (val v) u=read (val v) u*b^(z 1) := by
    rw [MullerSchupp.GrammarDifferences.read_append]
    change pow a (z 0)*read (val (Sum.elim v z)) l=read (val (Sum.elim v z)) l*(pow b (z 1)*1) ↔ _
    rw [show read (val (Sum.elim v z)) l=read (val v) u from lift_val _ _ _,natPow_project,natPow_project,mul_one]
  constructor
  · rintro ⟨n,k,hn,hk,e⟩
    let z : Fin 2→ℕ := fun i => if i=0 then n else k
    exact ⟨z,⟨by simp [z,hn],by simp [z,hk]⟩,(normalize z).mpr (by simpa [z] using e)⟩
  · rintro ⟨z,⟨h₁,h₂⟩,hz⟩
    exact ⟨_,_,h₁,h₂,(normalize z).mp hz⟩

private theorem transport_iff (a b g : G) :
    Related a (conj g b) ↔
      (∃ p q : ℕ, 0<p ∧ 0<q ∧ a^p*g=g*b^q) ∨
      (∃ p q : ℕ, 0<p ∧ 0<q ∧ a^p*g=g*(b⁻¹)^q) := by
  have e (p q : ℕ) (b' : G) : a^p=MulAut.conj g (b'^q) ↔ a^p*g=g*b'^q := by
    rw [MulAut.conj_apply]
    constructor
    · intro h; simp [h,mul_assoc]
    · intro h; rw [←h,mul_inv_cancel_right]
  have pos (p q : ℕ) : pow a p=pow (conj g b) q ↔ a^p*g=g*b^q := by
    rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project,natPow_project]
    exact e _ _ _
  have neg (p q : ℕ) : pow a p=MullerSchupp.GroupComparisons.GroupLaw.inv (pow (conj g b) q) ↔ a^p*g=g*(b⁻¹)^q := by
    rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project,natPow_project,←e]
    change a^p=(MulAut.conj g (b^q))⁻¹ ↔ a^p=MulAut.conj g ((b⁻¹)^q)
    rw [inv_pow,map_inv]
  constructor
  · rintro ⟨p,q,hp,hq,keep|flip⟩
    · exact Or.inl ⟨p,q,hp,hq,(pos p q).mp keep⟩
    · exact Or.inr ⟨p,q,hp,hq,(neg p q).mp flip⟩
  · rintro (⟨p,q,hp,hq,keep⟩|⟨p,q,hp,hq,flip⟩)
    · exact ⟨p,q,hp,hq,Or.inl ((pos p q).mpr keep)⟩
    · exact ⟨p,q,hp,hq,Or.inr ((neg p q).mpr flip)⟩

theorem semilinear [Finite I] {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (u : List (Atom G I)) (a b : G) :
    IsSemilinearSet {v : I→ℕ | Related a (conj (read (val v) u) b)} := by
  have h := (exact_set m wp u a b).union (exact_set m wp u a b⁻¹)
  convert h using 1
  ext v; exact transport_iff _ _ _

theorem progression {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (u : List (Atom G Unit)) (a b : G)
    (recurring : ∀B:ℕ,∃t>B,Related a (conj (read (val (fun _ => t)) u) b)) :
    ∃ t h : ℕ, 0<h ∧ ∀s:ℕ,Related a (conj (read (val (fun _ => t+s*h)) u) b) := by
  have co (B : ℕ) : ∃ v∈{v : Unit→ℕ | Related a (conj (read (val v) u) b)},∀i,B<v i := by
    obtain ⟨t,h,yes⟩ := recurring B
    exact ⟨fun _ => t,yes,fun _ => h⟩
  obtain ⟨v,e,pos,ray⟩ := WellNestedWordProblem.PowerRays.positive_ray (semilinear m wp u a b) co
  exact ⟨v (),e (),pos (),fun s => ray s⟩

#print axioms progression
end WNPlane.DirectionTimes
