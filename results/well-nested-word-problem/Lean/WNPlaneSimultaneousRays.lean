import WNPlanePowerProgression
import WNPlaneCommensurator

/-! Finitely many subgroup-valued power products can be linearized on the
same prescribed subprogression. Persistent variation forces the extracted
increment to have infinite order. -/
namespace WNPlane.Transversal
open WellNestedWordProblem.Geometry.Itineraries WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I G T : Type} [Group G]

def Ray (P : ℕ→G) (H : Subgroup G) (t h : ℕ) := ∃ c∈H,∀ s:ℕ, P (t+s*h)=c^s*P t

theorem Ray.restrict {P : ℕ→G} {H : Subgroup G} {t h} (ray : Ray P H t h) (u k : ℕ) :
    Ray P H (t+u*h) (k*h) := by
  obtain ⟨c,hc,all⟩ := ray
  refine ⟨c^k,H.pow_mem hc k,fun s => ?_⟩
  rw [show t+u*h+s*(k*h)=t+(s*k+u)*h by ring,all,all,pow_add,←mul_assoc,←pow_mul,Nat.mul_comm k s]

theorem simultaneous (is : List I) (P : I→ℕ→G) (H : I→Subgroup G)
    (next : ∀i∈is,∀t h:ℕ,0<h→∃u k:ℕ,0<k ∧ Ray (P i) (H i) (t+u*h) (k*h))
    (a b : ℕ) (pos : 0<b) :
    ∃u k:ℕ,0<k ∧ ∀i∈is,Ray (P i) (H i) (a+u*b) (k*b) := by
  induction is generalizing a b with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons i is ih =>
    obtain ⟨u,k,hk,rest⟩ := ih (fun j hj => next _ (List.mem_cons_of_mem _ hj)) a b pos
    obtain ⟨v,l,hl,here⟩ := next i (by simp) (a+u*b) (k*b) (Nat.mul_pos hk pos)
    have start : a+u*b+v*(k*b)=a+(u+v*k)*b := by ring
    have step : l*(k*b)=l*k*b := by ring
    refine ⟨u+v*k,l*k,Nat.mul_pos hl hk,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · simpa only [start,step] using here
    · simpa only [start,step] using (rest j mem).restrict v l

theorem simultaneous_polynomials {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (is : List I) (l : I→List (Atom G Unit)) (H : I→Subgroup G)
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤)
    (growth : ∀i∈is,RelativePolynomial S (H i)) (mem : ∀i∈is,∀s,polynomial (l i) s∈H i)
    (a b : ℕ) (positive : 0<b) :
    ∃u k:ℕ,0<k ∧ ∀i∈is,Ray (polynomial (l i)) (H i) (a+u*b) (k*b) := by
  refine simultaneous is _ H (fun i hi t h _ => ?_) a b positive
  obtain ⟨u,k,pos,c,hc,eq⟩ := power_subprogression m wp _ fin gen (H i) (growth _ hi) t h (fun j => mem _ hi _)
  refine ⟨u,k,pos,c,hc,fun s => ?_⟩
  rw [show t+u*h+s*(k*h)=t+(u+s*k)*h by ring]
  exact eq _

def Persistent (P : ℕ→G) := ∀t h:ℕ,0<h→¬∀s:ℕ,P (t+s*h)=P t

theorem infinite_increment {P : ℕ→G} (nonconstant : Persistent P) {t h : ℕ} (pos : 0<h) {c : G}
    (ray : ∀s:ℕ,P (t+s*h)=c^s*P t) : MullerSchupp.ParentCosets.InfiniteOrder c := by
  intro j jp eq
  apply nonconstant t (j*h) (Nat.mul_pos jp pos)
  intro s
  rw [←Nat.mul_assoc,ray,Nat.mul_comm s j,pow_mul,←natPow_project c j,eq]
  change (1:G)^s*P t=P t
  simp

#print axioms simultaneous_polynomials
end WNPlane.Transversal
