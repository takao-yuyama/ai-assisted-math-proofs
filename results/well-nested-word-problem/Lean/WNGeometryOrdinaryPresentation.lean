import WNGeometryCosetCombing

/-! Transfer the relative linear area bound for the electric graph to an
ordinary finite presentation by lifting each derivation at its actual group vertex. -/
namespace WellNestedWordProblem.Geometry.Electric.Combing
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
attribute [local instance] toGroup

@[local simp] private theorem law_one : (GroupLaw.one:G)=1 := rfl
@[local simp] private theorem law_mul (a b:G) : GroupLaw.mul a b=a*b := rfl
@[local simp] private theorem law_inv (a:G) : GroupLaw.inv a=a⁻¹ := rfl

noncomputable def tagWord (m : Marking ev) (P : Presentation A) (x:G) :
    Tagged T A → FreeGroup T
  | .ordinary t => FreeGroup.of t
  | .inverseOrdinary t => (FreeGroup.of t)⁻¹
  | .peripheral j h _ => increment m P j x h

noncomputable def liftWord (m : Marking ev) (P : Presentation A) (x:G) :
    List (Tagged T A) → FreeGroup T
  | [] => 1
  | t::w => tagWord m P x t * liftWord m P (x*value ev t) w

theorem lift_append (m : Marking ev) (P : Presentation A) (u v : List (Tagged T A)) (x:G) :
    liftWord m P x (u++v) = liftWord m P x u * liftWord m P (x * read (value ev) u) v := by
  induction u generalizing x with
  | nil => simp [liftWord,MullerSchupp.GrammarDifferences.read]
  | cons t u ih => simp [liftWord,MullerSchupp.GrammarDifferences.read,ih,mul_assoc]

theorem lifted_value (m : Marking ev) (P : Presentation A) (x : G) (w : List (Tagged T A)) :
    FreeGroup.lift ev (liftWord m P x w)=read (value ev) w := by
  induction w generalizing x with
  | nil => simp [liftWord,MullerSchupp.GrammarDifferences.read]
  | cons t w ih =>
    have e : FreeGroup.lift ev (tagWord m P x t)=value ev t := by
      cases t with
      | ordinary t => simp [tagWord,value]
      | inverseOrdinary t => simp [tagWord,value]
      | peripheral j h hh => exact increment_value m P j x h hh
    simp [liftWord,MullerSchupp.GrammarDifferences.read,ih,e]

private theorem finite_values (m : Marking ev) (P : Presentation A)
    (big : Powers.BigPowers A.gen) (w : List (Tagged T A)) :
    ∃ ls : List (FreeGroup T), ∀ x, liftWord m P x w∈ls := by
  induction w with
  | nil => exact ⟨[1],fun x => by simp [liftWord]⟩
  | cons t w ih =>
    obtain ⟨ds,dmem⟩ := ih
    have e : ∃ ls : List (FreeGroup T), ∀ x, tagWord m P x t∈ls := by
      cases t with
      | ordinary t => exact ⟨[FreeGroup.of t],fun x => by simp [tagWord]⟩
      | inverseOrdinary t => exact ⟨[(FreeGroup.of t)⁻¹],fun x => by simp [tagWord]⟩
      | peripheral j h hh => exact finite_increments m P big j h hh
    obtain ⟨cs,cmem⟩ := e
    exact ⟨cs.flatMap (fun a => ds.map (a*·)), fun x =>
      List.mem_flatMap.mpr ⟨_,cmem x,List.mem_map.mpr ⟨_,dmem (x*value ev t),rfl⟩⟩⟩

/-- Ordinary derivations in the free group, with the number of relator uses.
Each multiplication gives the product in the free group (so free reduction is free). -/
inductive NormalArea {F : Type} [Group F] (R : List F) : F → F → Nat → Prop
  | refl (a) : NormalArea R a a 0
  | sym : NormalArea R a b k → NormalArea R b a k
  | trans : NormalArea R a b k → NormalArea R b c l → NormalArea R a c (k+l)
  | mul : NormalArea R a b k → NormalArea R c d l → NormalArea R (a*c) (b*d) (k+l)
  | relator (r) : r∈R → NormalArea R r 1 1

private theorem inverse_lifts (m : Marking ev) (P : Presentation A) (x : G) (t : Tagged T A) :
    liftWord m P x [t,inverseTag m P t]=1 := by
  cases t with
  | ordinary t => simp [liftWord,tagWord,inverseTag]
  | inverseOrdinary t => simp [liftWord,tagWord,inverseTag]
  | peripheral j h hh => simp [liftWord,tagWord,inverseTag,value,increment,mul_assoc]

private theorem derivation_lifts (m : Marking ev) (P : Presentation A)
    (mixed : List (List (Tagged T A))) (ordinary : List (FreeGroup T))
    (valid : ∀ r∈mixed, read (value ev) r=GroupLaw.one)
    (member : ∀ r∈mixed, ∀ x, liftWord m P x r∈ordinary)
    {u v : List (Tagged T A)} {k : Nat} (q : Relation m P (·∈mixed) u v k) (x:G) :
    NormalArea ordinary (liftWord m P x u) (liftWord m P x v) k := by
  induction q generalizing x with
  | refl => exact .refl _
  | sym _ ih => exact (ih x).sym
  | trans _ _ ih jh => exact (ih x).trans (jh x)
  | append a _ ih jh =>
    rw [lift_append,lift_append]
    have eq := a.sound valid
    rw [eq]
    exact (ih x).mul (jh _)
  | inverseRight t => rw [inverse_lifts]; exact .refl _
  | inverseLeft t =>
    have e := inverse_lifts m P x (inverseTag m P t)
    rw [double_inverseTag] at e
    rw [e]; exact .refl _
  | perMult j g h hg hh =>
    have e (x:G) : increment m P j x g * increment m P j (x*g) h=increment m P j x (g*h) := by
      simp [increment,mul_assoc]
    simpa [liftWord,tagWord,value,e] using NormalArea.refl (R:=ordinary) (increment m P j x (g*h))
  | perUnit j =>
    simpa [liftWord,tagWord,increment,value] using NormalArea.refl (R:=ordinary) 1
  | relator r hr => exact .relator _ (member r hr x)

/-- Ordinary signed spelling in a free group, allowing arbitrary unreduced inputs. -/
def ordinaryWord (w : List (T × Bool)) : FreeGroup T :=
  (w.map (fun (t,b) => if b then FreeGroup.of t else (FreeGroup.of t)⁻¹)).prod

private def signedTags (w : List (T × Bool)) : List (Tagged T A) :=
  w.map (fun (t,b) => if b then .ordinary t else .inverseOrdinary t)

private theorem lift_signed (m : Marking ev) (P : Presentation A) (x : G) (w : List (T × Bool)) :
    liftWord m P x (signedTags w)=ordinaryWord w := by
  induction w generalizing x with
  | nil => simp [signedTags,liftWord,ordinaryWord]
  | cons t w ih =>
    obtain ⟨t,b⟩ := t
    cases b
    · simpa [signedTags,ordinaryWord,liftWord,tagWord] using ih (x*value ev (.inverseOrdinary t))
    · simpa [signedTags,ordinaryWord,liftWord,tagWord] using ih (x*value ev (.ordinary t))

private theorem NormalArea.sound {S : List (FreeGroup T)}
    (valid : ∀ r∈S, FreeGroup.lift ev r=1) {a b : FreeGroup T} {k : Nat}
    (q : NormalArea S a b k) : FreeGroup.lift ev a=FreeGroup.lift ev b := by
  induction q with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | mul _ _ ih jh => simp [ih,jh]
  | relator r hr => simp [valid r hr]

/-- The ordinary relators are a finite list of actual free-group elements, with
linear area on every signed null word. -/
theorem ordinary_linear_presentation (m : Marking ev) (P : Presentation A)
    (big : Powers.BigPowers A.gen) (embedded : HyperbolicallyEmbedded m P) :
    ∃ (rels : List (FreeGroup T)) (L : Nat), (∀ r∈rels, FreeGroup.lift ev r=1) ∧
      ∀ w : List (T × Bool), FreeGroup.lift ev (ordinaryWord w)=1 ↔
        ∃ k≤L*w.length, NormalArea rels (ordinaryWord w) 1 k := by
  classical
  obtain ⟨mixed,L,valid,fill⟩ := finite_relative_presentation m P embedded
  let all := mixed.flatMap (fun r => (finite_values m P big r).choose)
  let rels := all.filter (fun r => decide (FreeGroup.lift ev r=1))
  have trueOrdinary (r) (hr : r∈rels) : FreeGroup.lift ev r=1 :=
    of_decide_eq_true (List.mem_filter.mp hr).2
  have mem (r) (hr : r∈mixed) (x:G) : liftWord m P x r∈rels :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,hr,(finite_values m P big r).choose_spec x⟩,
      decide_eq_true (by rw [lifted_value,valid r hr]; rfl)⟩
  refine ⟨rels,L,trueOrdinary,fun w => ⟨?_,?_⟩⟩
  · intro null
    let input : List (Tagged T A) := signedTags w
    have closed : read (value ev) input=GroupLaw.one := by
      rw [←lifted_value m P 1 input,show liftWord m P 1 input=ordinaryWord w from lift_signed ..,null]
      rfl
    obtain ⟨k,bound,der⟩ := (fill input).mp closed
    refine ⟨k,by simpa [input,signedTags] using bound,?_⟩
    exact lift_signed m P 1 w ▸ derivation_lifts m P mixed rels valid mem der 1
  · rintro ⟨k,bound,der⟩
    simpa using der.sound trueOrdinary

#print axioms ordinary_linear_presentation
end WellNestedWordProblem.Geometry.Electric.Combing
