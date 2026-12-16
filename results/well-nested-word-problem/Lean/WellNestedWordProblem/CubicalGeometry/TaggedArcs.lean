import WellNestedWordProblem.CubicalGeometry.ElectricMetric

/-! Geodesic sides carrying their actual ordinary/peripheral edge tags.
The tag on a geodesic issuing from a forbidden coset can equal that
coset only on the first edge. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G}

def TagStep (m : Marking ev) (P : I → Subgroup G) (x y : G) : Option (Coset P) → Prop
  | none => (wordDistance m).d x y ≤ 1
  | some u => x ∈ carrier P u ∧ y ∈ carrier P u

structure TaggedArc (m : Marking ev) (P : I → Subgroup G) where
  path : Arc (electricDistance m P)
  tag : Nat → Option (Coset P)
  step : ∀ i < path.n, TagStep m P (path.v i) (path.v (i+1)) (tag i)

variable {m : Marking ev} {P : I → Subgroup G}

theorem supply (a : Arc (electricDistance m P)) : ∃ s : TaggedArc m P, s.path=a := by
  classical
  have label (i) : ∃ t, i<a.n → TagStep m P (a.v i) (a.v (i+1)) t := by
    by_cases hi : i<a.n
    · have near := a.iso i (i+1) (by omega) (by omega)
      rcases short_raw m P (by omega : (electricDistance m P).d (a.v i) (a.v (i+1)) ≤ 1) with small|⟨c,hx,hy⟩
      · exact ⟨none,fun _ => small⟩
      · exact ⟨some c,fun _ => ⟨hx,hy⟩⟩
    · exact ⟨none,fun h => (hi h).elim⟩
  choose tag valid using label
  exact ⟨⟨a,tag,valid⟩,rfl⟩

theorem detour_join {u : Coset P} {x y z : G} {i j : Nat}
    (p : ElectricDetour m P u x y i) (q : ElectricDetour m P u y z j) : ElectricDetour m P u x z (i+j) := by
  induction p with
  | nil => simpa using q
  | @cons x y z n e _ ih => simpa [Nat.succ_add] using ElectricDetour.cons e (ih q)

theorem detour_reverse {u : Coset P} {x y : G} {i : Nat}
    (p : ElectricDetour m P u x y i) : ElectricDetour m P u y x i := by
  induction p with
  | nil => exact .nil _
  | @cons x y z n edge _ ih =>
    have rev : ElectricStep m P u y x := by
      rcases edge with e|⟨c,ne,hx,hy⟩
      · exact .inl (by rwa [(wordDistance m).symm])
      · exact .inr ⟨c,ne,hy,hx⟩
    exact detour_join ih (.cons rev (.nil _))

theorem TaggedArc.fragment (a : TaggedArc m P) (u : Coset P) (l k : Nat) (len : l+k≤a.path.n)
    (skip : ∀ j, l≤j → j<l+k → a.tag j ≠ some u) :
    ElectricDetour m P u (a.path.v l) (a.path.v (l+k)) k := by
  induction k generalizing l with
  | zero => exact .nil _
  | succ k ih =>
    have good := a.step l (by omega)
    have e : ElectricStep m P u (a.path.v l) (a.path.v (l+1)) := by
      cases tag : a.tag l with
      | none => rw [tag] at good; exact .inl good
      | some v =>
        obtain ⟨h0,h1⟩ := (tag ▸ good : TagStep m P _ _ (some v))
        exact .inr ⟨v,fun eq => skip l le_rfl (by omega) (eq ▸ tag),h0,h1⟩
    have more := ih (l+1) (by omega) (fun j lo hi => skip j (by omega) (by omega))
    simpa [show l+1+k=l+(k+1) by omega] using ElectricDetour.cons e more

theorem TaggedArc.between (a : TaggedArc m P) (u : Coset P) (i j : Nat) (hi : i≤a.path.n) (hj : j≤a.path.n)
    (skip : ∀ k, min i j≤k → k<max i j → a.tag k ≠ some u) :
    ∃ n, n=(electricDistance m P).d (a.path.v i) (a.path.v j) ∧
      ElectricDetour m P u (a.path.v i) (a.path.v j) n := by
  by_cases order : i≤j
  · have along := a.fragment u i (j-i) (by omega) (fun k lo up => skip k (by omega) (by omega))
    rw [show i+(j-i)=j by omega] at along
    exact ⟨_,(a.path.iso _ _ order hj).symm,along⟩
  · have along := a.fragment u j (i-j) (by omega) (fun k lo up => skip k (by omega) (by omega))
    rw [show j+(i-j)=i by omega] at along
    exact ⟨_,by rw [(electricDistance m P).symm,a.path.iso _ _ (by omega) hi],detour_reverse along⟩

noncomputable def TaggedArc.gate (a : TaggedArc m P) (u : Coset P) : Nat := by
  classical
  exact if 0<a.path.n ∧ a.tag 0 = some u then 1 else 0

theorem TaggedArc.gate_data (a : TaggedArc m P) (u : Coset P) (start : a.path.first ∈ carrier P u) :
    a.gate u ≤ a.path.n ∧ a.gate u ≤ 1 ∧ a.path.v (a.gate u) ∈ carrier P u ∧
    ∀ k, a.gate u ≤ k → k < a.path.n → a.tag k ≠ some u := by
  classical
  have first (k) (hk : k<a.path.n) (eq : a.tag k=some u) : k=0 := by
    have edge := a.step k hk
    rw [eq] at edge
    have bound := raw_short m P (x:=a.path.first) (y:=a.path.v (k+1)) (Or.inr ⟨u,start,edge.2⟩)
    rw [a.path.from_first _ (by omega)] at bound
    omega
  by_cases h : 0<a.path.n ∧ a.tag 0=some u
  · have edge := a.step 0 h.1
    rw [h.2] at edge
    rw [show a.gate u=1 by simp [TaggedArc.gate,h]]
    exact ⟨by omega,le_rfl,edge.2,fun k lo hi eq => by have := first k hi eq; omega⟩
  · rw [show a.gate u=0 by simp [TaggedArc.gate,h]]
    refine ⟨Nat.zero_le _,by omega,start,?_⟩
    intro k _ hk eq
    have e := first k hk eq
    subst k
    exact h ⟨hk,eq⟩

#print axioms TaggedArc.gate_data
end WellNestedWordProblem.CubicalGeometry.Depth
