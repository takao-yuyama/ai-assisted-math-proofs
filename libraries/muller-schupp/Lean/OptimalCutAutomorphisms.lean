import OptimalCutSelection

/-! Naturality under graph automorphisms of minimum boundary size and of
the crossing count that selects the nested cut family. -/
namespace MullerSchupp.OptimalCutAutomorphisms
open MullerSchupp.FiniteTightCuts MullerSchupp.OptimalCutScore MullerSchupp.OptimalCutGeometry MullerSchupp.OptimalCutSelection
variable {X : Type} {adj : X → X → Prop}

structure Aut (adj : X → X → Prop) where
  to : X → X
  back : X → X
  rightInv : ∀ x, to (back x)=x
  leftInv : ∀ x, back (to x)=x
  edge : ∀ a b, adj (to a) (to b) ↔ adj a b

variable (A : Aut adj)

def inverse : Aut adj where
  to := A.back
  back := A.to
  rightInv := A.leftInv
  leftInv := A.rightInv
  edge a b := by simpa only [A.rightInv] using (A.edge (A.back a) (A.back b)).symm

def pull (f : Cut X) : Cut X := fun x => f (A.to x)

@[simp] theorem pull_back (f : Cut X) : pull (inverse A) (pull A f)=f := funext (fun x => congrArg f (A.rightInv x))
@[simp] theorem back_pull (f : Cut X) : pull A (pull (inverse A) f)=f := funext (fun x => congrArg f (A.leftInv x))

def arc (e : Arc X) := (A.to e.1,A.to e.2)

@[simp] theorem back_arc (e : Arc X) : arc (inverse A) (arc A e)=e := by simp [arc,inverse,A.leftInv]
@[simp] theorem arc_back (e : Arc X) : arc A (arc (inverse A) e)=e := by simp [arc,inverse,A.rightInv]

theorem trail {a b es} (p : Trail adj a es b) : Trail adj (A.to a) (es.map (arc A)) (A.to b) := by
  induction p with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons ((A.edge _ _).mpr edge) ih

theorem tight {f : Cut X} (orig : Tight adj f) : Tight adj (pull A f) := by
  intro x y same
  obtain ⟨es,path,steady⟩ := orig (A.to x) (A.to y) same
  refine ⟨es.map (arc (inverse A)),?_,?_⟩
  · simpa only [inverse,A.leftInv] using trail (inverse A) path
  · intro e he; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    simpa [pull,arc,inverse,A.rightInv] using steady v hv

theorem boundary_iff (f : Cut X) (e : Arc X) : Boundary adj (pull A f) e ↔ Boundary adj f (arc A e) :=
  and_congr_left' (A.edge e.1 e.2).symm

theorem finite {f : Cut X} (orig : MullerSchupp.CutCard.Finite (Boundary adj f)) : MullerSchupp.CutCard.Finite (Boundary adj (pull A f)) := by
  obtain ⟨xs,all⟩ := orig
  exact ⟨xs.map (arc (inverse A)),fun e he => List.mem_map.mpr ⟨arc A e,all _ ((boundary_iff A f e).mp he),back_arc A e⟩⟩

theorem size {f : Cut X} (orig : MullerSchupp.CutCard.Finite (Boundary adj f)) : weight adj (pull A f)=weight adj f :=
  MullerSchupp.CutCard.bijection (arc A) (arc (inverse A)) (back_arc A) (arc_back A) (boundary_iff A f) (finite A orig)

theorem bounded {f : Cut X} {k : Nat} (orig : BoundaryBound adj k f) : BoundaryBound adj k (pull A f) := by
  obtain ⟨xs,cap,all⟩ := orig
  refine ⟨xs.map (arc (inverse A)),by simpa using cap,?_⟩
  intro e adjacent crossing
  have both := (boundary_iff A f e).mp ⟨adjacent,crossing⟩
  exact List.mem_map.mpr ⟨arc A e,all _ both.1 both.2,back_arc A e⟩

theorem crossing {f h : Cut X} (orig : Cross f h) : Cross (pull A f) (pull A h) := by
  intro a b; obtain ⟨x,hf,hg⟩ := orig a b
  exact ⟨A.back x,by simp [pull,A.rightInv,hf],by simp [pull,A.rightInv,hg]⟩

theorem score_equal {f : Cut X} (k : Nat) (orig : MullerSchupp.CutCard.Finite (Boundary adj f)) : score adj k f=score adj k (pull A f) := by
  apply MullerSchupp.CutCard.bijection (pull A) (pull (inverse A)) (pull_back A) (back_pull A) _ (finite_crossings adj k orig)
  intro h
  constructor
  · rintro ⟨t,b,c⟩; exact ⟨tight A t,bounded A b,crossing A c⟩
  · rintro ⟨t,b,c⟩
    exact ⟨by simpa using tight (inverse A) t,by simpa using bounded (inverse A) b,by simpa using crossing (inverse A) c⟩

def ray (r : Ray adj) : Ray adj where
  pt i := A.to (r.pt i)
  step i := (A.edge _ _).mpr (r.step i)
  escapes xs := by
    obtain ⟨N,avoid⟩ := r.escapes (xs.map A.back)
    refine ⟨N,?_⟩; intro n hn mem
    exact avoid _ hn (List.mem_map.mpr ⟨_,mem,A.leftInv _⟩)

theorem ray_restore (r : Ray adj) : ray (inverse A) (ray A r)=r := by
  cases r; simp [ray,inverse,A.leftInv]

theorem split_move {r s : Ray adj} {f : Cut X} (split : Splits r s f) :
    Splits (ray (inverse A) r) (ray (inverse A) s) (pull A f) := by
  obtain ⟨b,⟨n,rf⟩,⟨m,sf⟩⟩ := split
  refine ⟨b,⟨n,fun k hk => ?_⟩,⟨m,fun k hk => ?_⟩⟩
  · simpa only [ray,inverse,pull,A.rightInv] using rf k hk
  · simpa only [ray,inverse,pull,A.rightInv] using sf k hk

theorem pull_min {r s : Ray adj} {f : Cut X} (m : Minimum r s f) :
    Minimum (ray (inverse A) r) (ray (inverse A) s) (pull A f) := by
  refine ⟨finite A m.1,split_move A m.2.1,?_⟩
  intro g fg sg
  have castRay (u : Ray adj) : ray (inverse (inverse A)) (ray (inverse A) u)=u := ray_restore (inverse A) u
  have split := split_move (inverse A) sg
  rw [castRay,castRay] at split
  have bound := m.2.2 _ (finite (inverse A) fg) split
  rwa [size (inverse A) fg,← size A m.1] at bound

theorem pull_optimal {r s : Ray adj} {f : Cut X} {k} (opt : Optimal k r s f) :
    Optimal k (ray (inverse A) r) (ray (inverse A) s) (pull A f) := by
  refine ⟨pull_min A opt.1,by rw [size A opt.1.1]; exact opt.2.1,?_⟩
  intro g mg
  have moved := pull_min (inverse A) mg
  rw [ray_restore,ray_restore] at moved
  have bound := opt.2.2 (pull (inverse A) g) moved
  rwa [← score_equal (inverse A) k mg.1,score_equal A k opt.1.1] at bound

end MullerSchupp.OptimalCutAutomorphisms
