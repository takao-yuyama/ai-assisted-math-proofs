import WNGeometryFiniteCutQuotient
import Mathlib.Order.CountableDenseLinearOrder

/-! Rationally ordered families of distinct singleton cuts define an
invariant equivalence relation directly on a continuum. This quotient
has a coarser equivalence than the finite-separator quotient. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X]

structure RationalCuts (x y:X) where
  point:ℚ→X
  side:(t:ℚ)→SingletonCut (point t)
  injective:Function.Injective point
  left:∀t,x∈(side t).rightᶜ
  right:∀t,y∈(side t).leftᶜ
  nested:∀{i j:ℚ},i<j → (side i).rightᶜ⊂(side j).rightᶜ

def RationalCuts.restrictTo {x y:X} (a:RationalCuts x y) (v:ℚ↪oℚ) (b c:X)
    (bL:∀i,b∈(a.side (v i)).rightᶜ) (cR:∀i,c∈(a.side (v i)).leftᶜ):RationalCuts b c:=
  ⟨fun i=>a.point (v i),fun i=>a.side (v i),a.injective.comp v.injective,bL,cR,fun h=>a.nested (v.strictMono h)⟩

private noncomputable def above (b:ℚ):ℚ↪oℚ:=
  (Classical.choice (Order.embedding_from_countable_to_dense ℚ (Ioi b))).trans (OrderEmbedding.subtype _)

private theorem above_lt (b i:ℚ):b<above b i:=(Classical.choice (Order.embedding_from_countable_to_dense ℚ (Ioi b)) i).property

def RationalCuts.reverse {x y:X} (a:RationalCuts x y):RationalCuts y x where
  point t:=a.point (-t)
  side t:=(a.side (-t)).swap
  injective:=a.injective.comp neg_injective
  left t:=a.right (-t)
  right t:=a.left (-t)
  nested {i j} ij:=by
    have z:=a.nested (neg_lt_neg ij)
    have sub:(a.side (-j)).left⊆(a.side (-i)).left:=by
      rw [←(a.side (-j)).closure_side,←(a.side (-i)).closure_side];exact closure_mono z.le
    apply ssubset_of_subset_of_ne (compl_subset_compl.mpr sub)
    intro e
    have got:=congrArg frontier e
    change frontier (a.side (-i)).swap.rightᶜ=frontier (a.side (-j)).swap.rightᶜ at got
    rw [(a.side (-i)).swap.front,(a.side (-j)).swap.front] at got
    exact ij.ne (neg_injective (a.injective (singleton_eq_singleton_iff.mp got)))

theorem RationalCuts.triangle {x z:X} (a:RationalCuts x z) (y:X):
    Nonempty (RationalCuts x y) ∨ Nonempty (RationalCuts y z):=by
  classical
  by_cases hit:∃t,y∈(a.side t).rightᶜ
  · obtain ⟨t,ht⟩:=hit
    exact Or.inr ⟨a.restrictTo (above t) y z (fun i=>(a.nested (above_lt t i)).le ht) (fun i=>a.right _)⟩
  push Not at hit
  have safe {t:ℚ} (neq:a.point t≠y):y∈(a.side t).leftᶜ:=by
    intro yl
    have yr:y∈(a.side t).right:=by simpa using hit t
    exact neq ((show y=a.point t from (show y∈({a.point t}:Set X) from (a.side t).seam ▸
      (show y∈(a.side t).left∩(a.side t).right from ⟨yl,yr⟩))).symm)
  by_cases old:∃t,a.point t=y
  · obtain ⟨t,eq⟩:=old
    exact Or.inl ⟨a.restrictTo (above t) x y (fun i=>a.left _) (fun i=>safe (fun bad=>
      (above_lt t i).ne (a.injective (eq.trans bad.symm))))⟩
  · exact Or.inl ⟨a.restrictTo (OrderIso.refl ℚ).toOrderEmbedding x y (fun i=>a.left _) (fun i=>safe (fun bad=>old ⟨_,bad⟩))⟩

def rationalCutSetoid (X:Type) [TopologicalSpace X] [ConnectedSpace X]:Setoid X where
  r x y:=IsEmpty (RationalCuts x y)
  iseqv:=⟨fun x=>⟨fun a=>((show x∈(a.side 0).left∪(a.side 0).right from (a.side 0).cover ▸ mem_univ _).elim
    (a.right 0) (a.left 0))⟩,fun h=>⟨fun a=>h.false a.reverse⟩,
    fun {x y z} l r=>⟨fun a=>(a.triangle y).elim (fun ⟨b⟩=>l.false b) (fun ⟨b⟩=>r.false b)⟩⟩

theorem finite_implies_rational {x y:X} (h:(finiteCutSetoid X).r x y):(rationalCutSetoid X).r x y:=by
  constructor;intro a
  have f:(singletonSeparators x y).Finite:=h
  apply Set.infinite_range_of_injective a.injective (f.subset ?_)
  rintro p ⟨i,rfl⟩;exact ⟨a.side i,a.left i,a.right i⟩

def RationalCuts.map {x y:X} (a:RationalCuts x y) (f:X≃ₜX):RationalCuts (f x) (f y) where
  point i:=f (a.point i)
  side i:=(a.side i).map f
  injective:=f.injective.comp a.injective
  left i:=fun ⟨w,wu,e⟩=>a.left i (f.injective e ▸ wu)
  right i:=fun ⟨w,wu,e⟩=>a.right i (f.injective e ▸ wu)
  nested {i j} h:=by
    change (f '' (a.side i).right)ᶜ ⊂ (f '' (a.side j).right)ᶜ
    rw [←f.image_compl,←f.image_compl];exact f.injective.image_strictMono (a.nested h)

def rationalCutMap (f:X≃ₜX):Quotient (rationalCutSetoid X)→Quotient (rationalCutSetoid X):=
  Quotient.map f (fun {x y} h=>⟨fun a=>h.false (by simpa using a.map f.symm)⟩)

#print axioms rationalCutSetoid
#print axioms rationalCutMap
end WellNestedWordProblem.Geometry.RayBoundary
