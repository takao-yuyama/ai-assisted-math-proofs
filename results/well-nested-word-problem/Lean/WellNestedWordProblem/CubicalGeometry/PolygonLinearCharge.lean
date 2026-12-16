import WellNestedWordProblem.CubicalGeometry.PolygonSurgery

/-! The total signed charge of a relative geodesic polygon grows at
most linearly in its number of sides. Balanced cuts have two children,
and splitting a chord into unit sides costs only logarithmically many
additional sides. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Potentials
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

private def Realized (m : Marking ev) (P : I → Subgroup G) (n k : Nat) : Prop :=
  ∃ (v : Potentials m P) (s : List (TaggedArc m P)) (x : G), s.length=n ∧
    Chain x x s ∧ v.covers s ∧ (v.score s).toNat=k

private theorem realized_zero (n : Nat) : Realized m P n 0 := by
  classical
  let v : Potentials m P := ⟨∅,fun _ _ => 0,by simp⟩
  let x : G := GroupLaw.one
  let e := TaggedArc.point m P x
  have loop_ (k : Nat) : Chain x x (List.replicate k e) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ]; exact ⟨rfl,ih⟩
  exact ⟨v,_,x,List.length_replicate,loop_ n,by simp [covers,v],by simp [score,v]⟩

private theorem peak [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ f : Nat → Nat, ∀ n, Realized m P n (f n) ∧ ∀k, Realized m P n k → k≤f n := by
  classical
  choose M hem using bounded C Q hyp qc am
  let f (n : Nat) := Nat.findGreatest (Realized m P n) (M n)
  refine ⟨f,fun n => ⟨Nat.findGreatest_spec (Nat.zero_le _) (realized_zero n),?_⟩⟩
  rintro k yes
  apply Nat.le_findGreatest _ yes
  obtain ⟨v,s,x,len,loop_,whole,rfl⟩ := yes
  have bound := hem n v s x loop_ whole len.le
  omega

theorem linear [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ D : Nat, ∀ (v : Potentials m P) (s : List (TaggedArc m P)) (x : G),
    Chain x x s → v.covers s → v.score s ≤ (D*(s.length+1):Nat) := by
  classical
  obtain ⟨δ,hyper⟩ := coned_hyperbolic m C Q hyp P qc
  obtain ⟨f,peak_⟩ := peak C Q hyp qc am
  let A := 48*(δ+1)
  obtain ⟨N,cheap⟩ := WellNestedWordProblem.CubicalGeometry.Polygon.logarithmic_cost (30*A)
  have cut (n : Nat) (start : n>max N 4) : ∃ p, WellNestedWordProblem.CubicalGeometry.Polygon.Cut A n p ∧ f n≤(p.map f).sum := by
    obtain ⟨v,s,x,len,loop_,whole,weight⟩ := (peak_ n).1
    obtain ⟨l,a,h,b,r,eq,bal,bal',near⟩ := balanced_wings δ hyper s x loop_ (by omega)
    rw [len] at bal bal' near
    rw [eq] at loop_ whole weight
    obtain ⟨c,left,right,z,w,ch,pl,pr,vl,vr,ll,lr,sum⟩ := cut_wings v x l h r a b loop_ whole _ near
    have xl := (peak_ left.length).2 _ ⟨v,left,z,rfl,pl,vl,rfl⟩
    have xr := (peak_ right.length).2 _ ⟨v,right,w,rfl,pr,vr,rfl⟩
    have nlen : n=l.length+h.length+r.length+2 := by rw [←len,eq]; simp; omega
    have co : 2*c+4≤A*(n.log2+1) := by dsimp [A]; nlinarith
    have high := cheap n (by omega)
    have linearBudget : 30*A*(n.log2+1)≤n := by
      have sq (k : Nat) : k≤k^2 := by cases k <;> nlinarith
      exact (sq _).trans high
    have pay : 24*(c+2)≤n := by nlinarith
    refine ⟨[left.length,right.length],⟨?_,?_,?_,?_⟩,?_⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl <;> omega
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  obtain ⟨D,bound⟩ := WellNestedWordProblem.CubicalGeometry.Polygon.linear f A (max N 4) cut
  refine ⟨D,fun v s x loop_ whole => ?_⟩
  have low := (peak_ s.length).2 _ ⟨v,s,x,rfl,loop_,whole,rfl⟩
  have high := bound s.length
  omega

#print axioms linear
end WellNestedWordProblem.CubicalGeometry.Depth.Potentials
