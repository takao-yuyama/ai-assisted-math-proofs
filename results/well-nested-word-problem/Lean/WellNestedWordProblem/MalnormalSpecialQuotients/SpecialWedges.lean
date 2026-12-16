import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalCover
import Mathlib.GroupTheory.CoprodI

/-! A one-point union of local Artin models is a local model
over the disjoint union of their label graphs. Its Artin group
has the free product presentation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open Monoid
set_option maxHeartbeats 2900000
noncomputable section

variable {I : Type} {L V : I→Type} (E : ∀ i,L i→L i→Prop)
variable (o : ∀ i,V i)

def wedgeLabels (a b : Σ i,L i) : Prop :=
  ∃ h : a.1=b.1,E b.1 (h ▸ a.2) b.2

abbrev WedgeSites := Option ((i : I)×{x : V i // x≠o i})

def wedgeSite (i : I) (x : V i) : WedgeSites o := by
  classical
  exact if h : x=o i then none else some ⟨i,⟨x,h⟩⟩

@[simp] theorem wedge_site_root (i : I) : wedgeSite o i (o i)=none := by simp [wedgeSite]

theorem wedge_site_injective (i : I) : Function.Injective (wedgeSite o i) := by
  classical
  intro x y eq
  by_cases atX : x=o i <;> by_cases atY : y=o i
  · exact atX.trans atY.symm
  · simp [wedgeSite,atX,atY] at eq
  · simp [wedgeSite,atX,atY] at eq
  · have same : (⟨i,⟨x,atX⟩⟩ : (i : I)×{x : V i // x≠o i})=⟨i,⟨y,atY⟩⟩ := by
      simpa only [wedgeSite,dite_eq_right atX,dite_eq_right atY,Option.some.injEq] using eq
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp same).2)

theorem different_wedge_sites_meet_at_root {i j : I} (ne : i≠j) {x : V i} {y : V j}
    (eq : wedgeSite o i x=wedgeSite o j y) : x=o i ∧ y=o j := by
  classical
  by_cases atX : x=o i <;> by_cases atY : y=o j
  · exact ⟨atX,atY⟩
  · simp [wedgeSite,atX,atY] at eq
  · simp [wedgeSite,atX,atY] at eq
  · have same : (⟨i,⟨x,atX⟩⟩ : (i : I)×{x : V i // x≠o i})=⟨j,⟨y,atY⟩⟩ := by
      simpa only [wedgeSite,dite_eq_right atX,dite_eq_right atY,Option.some.injEq] using eq
    exact (ne (congrArg Sigma.fst same)).elim

private def relationImage {A B : Type} (f : A→B) (r : A→A→Prop) (x y : B) : Prop :=
  ∃ a b,r a b ∧ f a=x ∧ f b=y

private theorem relation_image_corners {A B : Type} (f : A→B) (inj : Function.Injective f)
    {r s : A→A→Prop} (corner : Corners r s) :
    Corners (relationImage f r) (relationImage f s) := by
  rintro x y z ⟨u,v,uv,ux,rfl⟩ ⟨p,q,pq,px,rfl⟩
  obtain rfl : p=u := inj (px.trans ux.symm)
  obtain ⟨w,vw,qw⟩ := corner uv pq
  exact ⟨f w,⟨v,w,vw,rfl,rfl⟩,⟨q,w,qw,rfl,rfl⟩⟩

private theorem relation_image_swap {A B : Type} (f : A→B) (r : A→A→Prop) :
    relationImage f (Function.swap r)=Function.swap (relationImage f r) := by
  funext x y
  apply propext
  exact ⟨fun ⟨a,b,h,hx,hy⟩=>⟨b,a,h,hy,hx⟩,fun ⟨a,b,h,hx,hy⟩=>⟨b,a,h,hy,hx⟩⟩

def wedgeLocal (X : ∀ i,Local (E i) (V i)) : Local (wedgeLabels E) (WedgeSites o) where
  edge a := relationImage (wedgeSite o a.1) ((X a.1).edge a.2)
  injective_edges a := by
    refine ⟨?_,?_⟩
    · rintro x y z ⟨u,v,uv,ux,rfl⟩ ⟨p,q,pq,px,rfl⟩
      obtain rfl : p=u := wedge_site_injective o a.1 (px.trans ux.symm)
      exact congrArg (wedgeSite o a.1) ((X a.1).injective_edges a.2 |>.next uv pq)
    · rintro x y z ⟨u,v,uv,rfl,vy⟩ ⟨p,q,pq,rfl,qy⟩
      obtain rfl : q=v := wedge_site_injective o a.1 (qy.trans vy.symm)
      exact congrArg (wedgeSite o a.1) ((X a.1).injective_edges a.2 |>.prev uv pq)
  corners := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨same,commute⟩
    change i=j at same
    subst j
    obtain ⟨pp,np,pn,nn⟩ := (X i).corners a b commute
    let f := wedgeSite o i
    let inj := wedge_site_injective o i
    let A := (X i).edge a
    let B := (X i).edge b
    refine ⟨relation_image_corners f inj pp,?_,?_,?_⟩
    · change Corners (Function.swap (relationImage f A)) (relationImage f B)
      rw [←relation_image_swap]
      exact relation_image_corners f inj (r:=Function.swap A) (s:=B) np
    · change Corners (relationImage f A) (Function.swap (relationImage f B))
      rw [←relation_image_swap]
      exact relation_image_corners f inj (r:=A) (s:=Function.swap B) pn
    · change Corners (Function.swap (relationImage f A)) (Function.swap (relationImage f B))
      rw [←relation_image_swap,←relation_image_swap]
      exact relation_image_corners f inj (r:=Function.swap A) (s:=Function.swap B) nn

def wedgeArtinInclusion (i : I) : Artin (E i)→*Artin (wedgeLabels E) :=
  artinLift (fun a=>gen (wedgeLabels E) ⟨i,a⟩) (fun _ _ h=>gen_commute ⟨rfl,h⟩)

@[simp] theorem wedge_artin_inclusion_gen (i : I) (a : L i) :
    wedgeArtinInclusion E i (gen (E i) a)=gen (wedgeLabels E) ⟨i,a⟩ :=
  artinLift_gen ..

def readsWedgeArtin : Artin (wedgeLabels E)→*CoprodI (fun i=>Artin (E i)) :=
  artinLift (fun a=>CoprodI.of (gen (E a.1) a.2)) (by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨same,h⟩
    change i=j at same
    subst j
    let j : Artin (E i)→*CoprodI (fun k=>Artin (E k)) := CoprodI.of (M:=fun k=>Artin (E k)) (i:=i)
    change j (gen (E i) a)*j (gen (E i) b)=j (gen (E i) b)*j (gen (E i) a)
    rw [←map_mul,←map_mul,(gen_commute (show E i a b from h)).eq])

theorem reads_wedge_artin_inclusion (i : I) :
    (readsWedgeArtin E).comp (wedgeArtinInclusion E i)=CoprodI.of (M:=fun i=>Artin (E i)) (i:=i) := by
  apply PresentedGroup.ext
  intro a
  change readsWedgeArtin E (wedgeArtinInclusion E i (gen (E i) a))=CoprodI.of (M:=fun i=>Artin (E i)) (i:=i) (gen (E i) a)
  rw [wedge_artin_inclusion_gen]
  exact artinLift_gen ..

theorem path_in_wedge (X : ∀ i,Local (E i) (V i)) (i : I) {x y : V i} {g : Artin (E i)}
    (p : Path (X i) x g y) :
    Path (wedgeLocal E o X) (wedgeSite o i x) (wedgeArtinInclusion E i g) (wedgeSite o i y) := by
  induction p with
  | nil => rw [map_one];exact .nil _
  | plus a _ e ih =>
    rw [map_mul,wedge_artin_inclusion_gen]
    exact ih.plus ⟨i,a⟩ ⟨_,_,e,rfl,rfl⟩
  | minus a _ e ih =>
    rw [map_mul,map_inv,wedge_artin_inclusion_gen]
    exact ih.minus ⟨i,a⟩ ⟨_,_,e,rfl,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.path_in_wedge
