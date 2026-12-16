import WNBassCoordinates
/-! Injectivity for immersions of Bass--Serre trees. -/
namespace WellNestedWordProblem.BassSerre.Immersion
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {V W G H:Type} {s:Rooted V} {t:Rooted W}

structure StarMap (s:Rooted V) (t:Rooted W) where
  map : V→W
  root : map s.root=t.root
  edge : ∀{v w},s.Adj v w→t.Adj (map v) (map w)
  star : ∀{v x y},s.Adj v x→s.Adj v y→map x=map y→x=y

private theorem levels (f:StarMap s t) (v:V) :
    t.height (f.map v)=s.height v ∧ (v≠s.root→t.parent (f.map v)=f.map (s.parent v)) := by
  by_cases h:v=s.root
  · subst v; exact ⟨by rw [f.root,t.root_zero,s.root_zero],fun n=>False.elim (n rfl)⟩
  · have dec := s.lower v h
    obtain ⟨hp,pp⟩ := levels f (s.parent v)
    have step : s.Adj (s.parent v) v := Or.inr ⟨h,rfl⟩
    rcases f.edge step with down | up
    · have pr : s.parent v≠s.root := fun e=>down.1 ((congrArg f.map e).trans f.root)
      have back : s.Adj (s.parent v) (s.parent (s.parent v)) := Or.inl ⟨pr,rfl⟩
      have bad := f.star back step ((pp pr).symm.trans down.2)
      have lower := s.lower (s.parent v) pr
      rw [bad] at lower
      omega
    · have lower := t.lower (f.map v) up.1
      rw [up.2,hp] at lower
      exact ⟨lower.symm.trans dec,fun _=>up.2⟩
termination_by s.height v
decreasing_by have := s.lower v h; omega

private theorem same_vertex (f:StarMap s t) (x y:V) (eq:f.map x=f.map y) : x=y := by
  have heights := ((levels f x).1.symm.trans (congrArg t.height eq)).trans (levels f y).1
  by_cases hx:x=s.root
  · subst x; rw [s.root_zero] at heights; exact (s.zero_root y heights.symm).symm
  · have hy:y≠s.root := fun e=>hx (s.zero_root x (heights.trans ((congrArg s.height e).trans s.root_zero)))
    have parental := ((levels f x).2 hx).symm.trans ((congrArg t.parent eq).trans ((levels f y).2 hy))
    have pp := same_vertex f (s.parent x) (s.parent y) parental
    apply f.star (v:=s.parent x) (Or.inr ⟨hx,rfl⟩) (Or.inr ⟨hy,pp.symm⟩) eq
termination_by s.height x
decreasing_by have := s.lower x hx; omega

theorem vertex_injective (f:StarMap s t) : Function.Injective f.map := fun {_ _}=>same_vertex f _ _

variable [Group G] [Group H] (a:Action G V s) (b:Action H W t)
theorem group_injective (φ:G→*H) (f:StarMap s t)
    (equivariant:∀g v,f.map (a.act g v)=b.act (φ g) (f.map v))
    (faithful : ∀ g : G, a.act g s.root = s.root → φ g = 1 → g = 1) : Function.Injective φ := by
  apply (injective_iff_map_eq_one φ).mpr
  intro g hg
  apply faithful g _ hg
  apply vertex_injective f
  rw [equivariant,hg,act_one]

#print axioms group_injective
end WellNestedWordProblem.BassSerre.Immersion
