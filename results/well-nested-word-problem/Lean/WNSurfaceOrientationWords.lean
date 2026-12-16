import WNPlaneCyclic
import SurfaceMCFGTwoSheets
import Mathlib.GroupTheory.PresentedGroup

/-! Rewrite the difference between the two Schreier products of
crosscap pairs as the standard orientable product of commutators.
The triangular change of generators is invertible in every group. -/
namespace WellNestedWordProblem.SurfaceOrientation
variable {G H:Type} [Group G] [Group H]

def conj (p x:G) := p*x*p⁻¹
def cross (a b:G) := a*b*a⁻¹*b⁻¹

def attach (p:G) : List (G×G)→List (G×G)
  | [] => []
  | (a,b)::w => (conj p a,conj p b)::attach (p*(b*a)) w

def detach (p:G) : List (G×G)→List (G×G)
  | [] => []
  | (a,b)::w => (conj p⁻¹ a,conj p⁻¹ b)::detach ((b*a)*p) w

def clashes (w:List (G×G)) := (w.map (fun x=>cross x.1 x.2)).prod
def direct (w:List (G×G)) := (w.map (fun x=>x.1*x.2)).prod
def opposite (w:List (G×G)) := (w.map (fun x=>x.2*x.1)).prod

theorem attach_detach (p:G) (w:List (G×G)) : attach p (detach p w)=w := by
  induction w generalizing p with
  | nil => rfl
  | cons h w ih =>
    obtain ⟨a,b⟩ := h
    simp only [detach,attach]
    have first (x:G) : conj p (conj p⁻¹ x)=x := by simp [conj,mul_assoc]
    have next : p*(conj p⁻¹ b*conj p⁻¹ a)=(b*a)*p := by simp [conj,mul_assoc]
    rw [first,first,next,ih]

theorem clash_eq (p:G) (w:List (G×G)) :
    clashes (attach p w)=conj p (direct w*(opposite w)⁻¹) := by
  induction w generalizing p with
  | nil => simp [clashes,attach,direct,opposite,conj]
  | cons h w ih =>
    obtain ⟨a,b⟩ := h
    change cross (conj p a) (conj p b)*clashes (attach (p*(b*a)) w)=conj p (((a*b)*direct w)*((b*a)*opposite w)⁻¹)
    rw [ih]
    unfold cross conj
    group

def pairMap (f:G→*H) (p:G×G) := (f p.1,f p.2)

theorem map_attach (f:G→*H) (p:G) (w:List (G×G)) : (attach p w).map (pairMap f)=attach (f p) (w.map (pairMap f)) := by
  induction w generalizing p with
  | nil => rfl
  | cons h w ih =>
    obtain ⟨x,y⟩ := h
    simp [attach,pairMap,conj,ih]

theorem attach_length (p:G) (w:List (G×G)) : (attach p w).length=w.length := by
  induction w generalizing p with | nil => rfl | cons h w ih => obtain ⟨a,b⟩ := h; exact congrArg Nat.succ (ih _)

theorem detach_length (p:G) (w:List (G×G)) : (detach p w).length=w.length := by
  induction w generalizing p with | nil => rfl | cons h w ih => obtain ⟨a,b⟩ := h; exact congrArg Nat.succ (ih _)

def tabulate (k:ℕ) (w:List (G×G)) (i:Fin k) := w.getD i.val (1,1)

theorem ofFn_tabulate (w:List (G×G)) (len:w.length=k) : List.ofFn (tabulate k w)=w := by
  subst k
  apply List.ext_getElem (by simp)
  intro n h j
  simp only [List.getElem_ofFn,tabulate]
  exact (List.getElem_eq_getD (h:=j) (1,1)).symm 

#print axioms clash_eq
end WellNestedWordProblem.SurfaceOrientation
