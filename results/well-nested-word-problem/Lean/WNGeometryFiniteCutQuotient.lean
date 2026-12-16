import WNGeometryCutPush
import WNGeometryCyclicSeams

/-! The relation of having finitely many separating singleton cuts is
a group-invariant equivalence relation. Its quotient already separates
the rational poles furnished by a hypothetical global cut, whereas
every periodic two-sided wall has its two poles in one class. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

def singletonSeparators (x y:X):Set X:={p | ∃A:SingletonCut p,x∈A.rightᶜ ∧ y∈A.leftᶜ}

theorem singletonSeparators_comm (x y:X):singletonSeparators x y=singletonSeparators y x:=by
  have flip (x y p:X) (h:p∈singletonSeparators x y):p∈singletonSeparators y x:=by
    obtain ⟨A,xl,yr⟩:=h;exact ⟨A.swap,yr,xl⟩
  exact Subset.antisymm (fun _=>flip x y _) (fun _=>flip y x _)

theorem singletonSeparators_triangle (x y z:X):singletonSeparators x z ⊆
    insert y (singletonSeparators x y∪singletonSeparators y z):=by
  rintro p ⟨A,xl,zr⟩
  by_cases e:p=y
  · exact Or.inl e
  · right
    by_cases yl:y∈A.left
    · right;exact ⟨A,fun yr=>e ((show y=p from (show y∈({p}:Set X) from A.seam ▸ (show y∈A.left∩A.right from ⟨yl,yr⟩))).symm),zr⟩
    · exact Or.inl ⟨A,xl,yl⟩

def finiteCutSetoid (X:Type) [TopologicalSpace X]:Setoid X where
  r x y:=(singletonSeparators x y).Finite
  iseqv:=⟨fun x=>finite_empty.subset (by
    rintro p ⟨A,xr,xl⟩
    exact False.elim ((show x∈A.left∪A.right from A.cover ▸ mem_univ _).elim xl xr)),
    fun {x y} incl=>singletonSeparators_comm x y ▸ incl,
    fun {x y z} a b=>((a.union b).insert y).subset (singletonSeparators_triangle x y z)⟩

theorem singletonSeparators_map (f:X≃ₜX) (x y:X):
    f '' singletonSeparators x y=singletonSeparators (f x) (f y):=by
  have map (g:X≃ₜX) (a b c:X) (h:c∈singletonSeparators a b):g c∈singletonSeparators (g a) (g b):=by
    obtain ⟨A,ha,hb⟩:=h
    exact ⟨A.map g,fun ⟨u,hu,eq⟩=>ha (g.injective eq ▸ hu),fun ⟨v,hv,eq⟩=>hb (g.injective eq ▸ hv)⟩
  apply Subset.antisymm
  · rintro z ⟨p,hp,rfl⟩;exact map f x y p hp
  · intro z hz
    exact ⟨f.symm z,by simpa using map f.symm (f x) (f y) z hz,f.apply_symm_apply z⟩

def finiteCutMap (f:X≃ₜX):Quotient (finiteCutSetoid X)→Quotient (finiteCutSetoid X):=
  Quotient.map f (fun {x y} h=>by
    change (singletonSeparators (f x) (f y)).Finite
    rw [←singletonSeparators_map]
    exact (show (singletonSeparators x y).Finite from h).image f)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem finite_cut_collapses_periodic [ConnectedSpace Y] {h:G} {r s:Y}
    (hi:Function.Injective (fun z:ℤ=>h^z)) (hp:Shadows m (repr r) (fun n=>h^n))
    (hn:Shadows m (repr s) (fun n=>h⁻¹^n)) (S:BoundarySides r s)
    (left:∀x,β h x∈S.left ↔ x∈S.left):
    Quotient.mk (finiteCutSetoid Y) r=Quotient.mk _ s:=by
  apply Quotient.sound
  apply finite_empty.subset
  rintro p ⟨A,yes,no⟩
  exact (singleton_preserves_periodic_pair m C hyp hi hp hn S left p A ⟨yes,no⟩).elim

include C hyp in
theorem finite_cut_quotient_separates [Infinite G] (endG:OneEnded ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ) (t:Triple Y):
    ∃(h:G)(r s:Y),Function.Injective (fun z:ℤ=>h^z) ∧ Shadows m (repr r) (fun n=>h^n) ∧
      Shadows m (repr s) (fun n=>h⁻¹^n) ∧ Quotient.mk (finiteCutSetoid Y) r≠Quotient.mk _ s:=by
  obtain ⟨A,h,hi,r,s,atR,atS,hp,hn⟩:=global_cut_separates_poles m C hyp endG wp tf p cut t
  have fr (n:Nat):β (h^n) r=r:=(fixes_power_iff m C hyp hi hp _).mpr
    ⟨1,by decide,by simpa using ((Commute.self_pow h n).symm.eq)⟩
  have fs (n:Nat):β (h^n) s=s:=(poles_fixed_together m C hyp hi hp hn _).mp (fr n)
  let a (n:Nat):=β (h^n) p
  have pp:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
  have outside:p∉({r,s}:Set Y):=fun e=>e.elim (fun e=>atR (e ▸ pp.2)) (fun e=>atS (e ▸ pp.1))
  have strict (i j:Nat) (less:i<j) (same:a i=a j):False:=by
    let k:=j-i
    have add:i+k=j:=by dsimp [k];omega
    have fix:β (h^k) p=p:=by
      apply (β (h^i)).injective
      rw [←Homeomorph.mul_apply,←map_mul,←pow_add,add];exact same.symm
    exact outside (WellNestedWordProblem.Geometry.CyclicWallTree.fixed_power_poles m C hyp hi hp hn k (by dsimp [k];omega) p fix)
  have inj:Function.Injective a:=by
    intro i j e;rcases lt_trichotomy i j with less|eq|less
    · exact (strict i j less e).elim
    · exact eq
    · exact (strict j i less e.symm).elim
  refine ⟨h,r,s,hi,hp,hn,fun same=>?_⟩
  have fin:(singletonSeparators r s).Finite:=Quotient.exact same
  apply (Set.infinite_range_of_injective inj) (fin.subset ?_)
  rintro z ⟨n,rfl⟩
  have sep:p∈singletonSeparators r s:=⟨A,atR,atS⟩
  have im:=mem_image_of_mem (β (h^n)) sep
  rwa [singletonSeparators_map,fr,fs] at im

#print axioms finite_cut_collapses_periodic
#print axioms finite_cut_quotient_separates
end WellNestedWordProblem.Geometry.RayBoundary
