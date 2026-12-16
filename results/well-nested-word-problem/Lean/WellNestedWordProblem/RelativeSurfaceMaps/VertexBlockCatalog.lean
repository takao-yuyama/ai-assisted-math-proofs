import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets

/-! A finite catalogue of marked vertex blocks, using the phases of
their turns and the partitions of their flags. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E}

/-- The relations on phases and flags determining an entire block. -/
@[ext] structure Signature (T : Type) where
  phases : Finset T
  sameSite : T → T → Prop
  sameDart : WellNestedWordProblem.GraphPair.Flag T → WellNestedWordProblem.GraphPair.Flag T → Prop
  sameOpen : WellNestedWordProblem.GraphPair.Flag T → WellNestedWordProblem.GraphPair.Flag T → Prop
  sameClosed : WellNestedWordProblem.GraphPair.Flag T → WellNestedWordProblem.GraphPair.Flag T → Prop

instance instFiniteSignature {T : Type} [Finite T] : Finite (Signature T) := by
  classical
  let _ := Fintype.ofFinite T
  apply Finite.of_injective (fun x : Signature T =>
    (x.phases,x.sameSite,x.sameDart,x.sameOpen,x.sameClosed))
  rintro ⟨p,s,d,o,c⟩ ⟨p',s',d',o',c'⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

private def relation {S X : Type} {active : S → Prop} (f : Subtype active → X) (a b : S) : Prop :=
  ∃ (ha : active a) (hb : active b), f ⟨a,ha⟩ = f ⟨b,hb⟩

private theorem relation_iff {S X : Type} {active : S → Prop} (f : Subtype active → X)
    (a b : Subtype active) : relation f a.val b.val ↔ f a = f b :=
  ⟨fun ⟨_,_,eq⟩ => eq,fun eq => ⟨a.property,b.property,eq⟩⟩

def signature (B : VertexBlock w) : Signature (Tag w) where
  phases := B.phases
  sameSite := relation B.site
  sameDart := relation B.owner
  sameOpen := relation (B.openClass ∘ B.owner)
  sameClosed := relation (B.closedClass ∘ B.owner)

/-- An isomorphism preserves each marked turn and its two flags, as
well as the two class partitions and the original sites. -/
structure Isomorphism (B C : VertexBlock w) where
  samePhases : B.phases = C.phases
  vertices : B.Vertex ≃ C.Vertex
  darts : B.Dart ≃ C.Dart
  opens : B.Open ≃ C.Open
  closeds : B.Closed ≃ C.Closed
  site : ∀ t : B.phases, vertices (B.site t) = C.site ⟨t.val,samePhases ▸ t.property⟩
  owner : ∀ f : Active B.phases, darts (B.owner f) = C.owner ⟨f.val,samePhases ▸ f.property⟩
  origin : ∀ d, vertices (B.origin d) = C.origin (darts d)
  label : ∀ d, C.label (darts d) = B.label d
  openClass : ∀ d, opens (B.openClass d) = C.openClass (darts d)
  closedClass : ∀ d, closeds (B.closedClass d) = C.closedClass (darts d)

private theorem equiv_of_same_fibres {S X Y : Type} (f : S → X) (g : S → Y)
    (f_onto : Function.Surjective f) (g_onto : Function.Surjective g)
    (same : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : X ≃ Y, ∀ a, e (f a) = g a := by
  let e := g ∘ Function.surjInv f_onto
  have mk (a : S) : e (f a) = g a :=
    (same _ _).mp (Function.surjInv_eq f_onto (f a))
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩,mk⟩
  · intro x y eq
    obtain ⟨a,rfl⟩ := f_onto x
    obtain ⟨b,rfl⟩ := f_onto y
    exact (same a b).mpr ((mk a).symm.trans (eq.trans (mk b)))
  · intro y
    obtain ⟨a,rfl⟩ := g_onto y
    exact ⟨f a,mk a⟩

private theorem relation_fibres {S X Y : Type} {P Q : S → Prop}
    {f : Subtype P → X} {g : Subtype Q → Y} {a b : Subtype P} {c d : Subtype Q}
    (same : relation f = relation g) (ac : a.val = c.val) (bd : b.val = d.val) :
    f a = f b ↔ g c = g d := by
  calc
    f a = f b ↔ relation f a.val b.val := (relation_iff f a b).symm
    _ ↔ relation g c.val d.val := by rw [same,ac,bd]
    _ ↔ g c = g d := relation_iff g c d

theorem isomorphism_of_signature_eq (B C : VertexBlock w) (same : B.signature = C.signature) :
    Nonempty (B.Isomorphism C) := by
  have used : B.phases = C.phases := congrArg Signature.phases same
  let phases : B.phases ≃ C.phases :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun t => by change t ∈ B.phases ↔ t ∈ C.phases; rw [used])
  let flags : Active B.phases ≃ Active C.phases :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun f => by change f.1 ∈ B.phases ↔ f.1 ∈ C.phases; rw [used])
  have siteEq (a b : B.phases) : B.site a = B.site b ↔ C.site (phases a) = C.site (phases b) :=
    relation_fibres (congrArg Signature.sameSite same) (a := a) (b := b)
      (c := phases a) (d := phases b) rfl rfl
  have dartEq (a b : Active B.phases) : B.owner a = B.owner b ↔ C.owner (flags a) = C.owner (flags b) :=
    relation_fibres (congrArg Signature.sameDart same) (a := a) (b := b)
      (c := flags a) (d := flags b) rfl rfl
  have openEq (a b : Active B.phases) :
      B.openClass (B.owner a) = B.openClass (B.owner b) ↔
        C.openClass (C.owner (flags a)) = C.openClass (C.owner (flags b)) :=
    relation_fibres (congrArg Signature.sameOpen same) (a := a) (b := b)
      (c := flags a) (d := flags b) rfl rfl
  have closedEq (a b : Active B.phases) :
      B.closedClass (B.owner a) = B.closedClass (B.owner b) ↔
        C.closedClass (C.owner (flags a)) = C.closedClass (C.owner (flags b)) :=
    relation_fibres (congrArg Signature.sameClosed same) (a := a) (b := b)
      (c := flags a) (d := flags b) rfl rfl
  obtain ⟨vertices,site⟩ := equiv_of_same_fibres B.site (C.site ∘ phases)
    B.site_onto (C.site_onto.comp phases.surjective) siteEq
  obtain ⟨darts,owner⟩ := equiv_of_same_fibres B.owner (C.owner ∘ flags)
    B.owner_onto (C.owner_onto.comp flags.surjective) dartEq
  obtain ⟨opens,openClass⟩ := equiv_of_same_fibres (B.openClass ∘ B.owner) (C.openClass ∘ C.owner ∘ flags)
    (B.open_onto.comp B.owner_onto) (C.open_onto.comp (C.owner_onto.comp flags.surjective)) openEq
  obtain ⟨closeds,closedClass⟩ := equiv_of_same_fibres (B.closedClass ∘ B.owner) (C.closedClass ∘ C.owner ∘ flags)
    (B.closed_onto.comp B.owner_onto) (C.closed_onto.comp (C.owner_onto.comp flags.surjective)) closedEq
  refine ⟨⟨used,vertices,darts,opens,closeds,site,owner,?_,?_,?_,?_⟩⟩
  · intro d
    obtain ⟨f,rfl⟩ := B.owner_onto d
    exact (congrArg vertices (B.flag_origin f)).trans ((site ⟨f.val.1,f.property⟩).trans
      ((C.flag_origin (flags f)).symm.trans (congrArg C.origin (owner f)).symm))
  · intro d
    obtain ⟨f,rfl⟩ := B.owner_onto d
    exact (congrArg C.label (owner f)).trans ((C.flag_label (flags f)).trans (B.flag_label f).symm)
  · intro d
    obtain ⟨f,rfl⟩ := B.owner_onto d
    exact (openClass f).trans (congrArg C.openClass (owner f)).symm
  · intro d
    obtain ⟨f,rfl⟩ := B.owner_onto d
    exact (closedClass f).trans (congrArg C.closedClass (owner f)).symm

private theorem relation_eq_of_equiv {S X Y : Type} {P Q : S → Prop}
    (eligible : ∀ x, P x ↔ Q x) (e : X ≃ Y) {f : Subtype P → X} {g : Subtype Q → Y}
    (map : ∀ a : Subtype P, e (f a) = g ⟨a.val,(eligible a.val).mp a.property⟩) :
    relation f = relation g := by
  funext a b
  apply propext
  constructor
  · rintro ⟨ha,hb,eq⟩
    exact ⟨(eligible a).mp ha,(eligible b).mp hb,
      (map ⟨a,ha⟩).symm.trans ((congrArg e eq).trans (map ⟨b,hb⟩))⟩
  · rintro ⟨ha,hb,eq⟩
    let x : Subtype P := ⟨a,(eligible a).mpr ha⟩
    let y : Subtype P := ⟨b,(eligible b).mpr hb⟩
    exact ⟨x.property,y.property,e.injective ((map x).trans (eq.trans (map y).symm))⟩

theorem Isomorphism.signature_eq {B C : VertexBlock w} (e : B.Isomorphism C) :
    B.signature = C.signature := by
  have phase (t : Tag w) : t ∈ B.phases ↔ t ∈ C.phases := by rw [e.samePhases]
  have flag (f : WellNestedWordProblem.GraphPair.Flag (Tag w)) : f.1 ∈ B.phases ↔ f.1 ∈ C.phases := phase f.1
  apply Signature.ext
  · exact e.samePhases
  · exact relation_eq_of_equiv phase e.vertices e.site
  · exact relation_eq_of_equiv flag e.darts e.owner
  · exact relation_eq_of_equiv flag e.opens (fun f =>
      (e.openClass (B.owner f)).trans (congrArg C.openClass (e.owner f)))
  · exact relation_eq_of_equiv flag e.closeds (fun f =>
      (e.closedClass (B.owner f)).trans (congrArg C.closedClass (e.owner f)))

theorem signature_eq_iff (B C : VertexBlock w) :
    B.signature = C.signature ↔ Nonempty (B.Isomorphism C) :=
  ⟨B.isomorphism_of_signature_eq C,fun ⟨e⟩ => e.signature_eq⟩

/-- A canonical finite index set for block types appearing among
the chosen class of blocks. -/
def Catalog (w : Multiword I E) (eligible : VertexBlock w → Prop) : Type :=
  {code : Signature (Tag w) // ∃ B : VertexBlock w, eligible B ∧ B.signature = code}

instance instFiniteCatalogOfFintype [Fintype I] (eligible : VertexBlock w → Prop) : Finite (Catalog w eligible) := by
  unfold Catalog
  infer_instance

variable {eligible : VertexBlock w → Prop}

noncomputable def Catalog.block (code : Catalog w eligible) : VertexBlock w :=
  Classical.choose code.property

theorem Catalog.valid (code : Catalog w eligible) : eligible code.block :=
  (Classical.choose_spec code.property).1

theorem Catalog.complete (B : VertexBlock w) (valid : eligible B) :
    ∃ code : Catalog w eligible, Nonempty (B.Isomorphism code.block) := by
  let code : Catalog w eligible := ⟨B.signature,B,valid,rfl⟩
  exact ⟨code, B.isomorphism_of_signature_eq code.block (Classical.choose_spec code.property).2.symm⟩

end WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.signature_eq_iff
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.Catalog.complete
