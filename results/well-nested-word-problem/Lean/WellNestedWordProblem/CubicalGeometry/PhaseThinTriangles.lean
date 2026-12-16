import WellNestedWordProblem.CubicalGeometry.PhaseBridgeEntries

/-! Uniform ordinary thinness at the vertices of electric triangles. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

theorem AllPhases.front {U : Set G} {a : TaggedArc m P} (h : AllPhases U a) (i : Nat) (hi : i≤a.path.n) :
    AllPhases U (a.front i hi) :=
  fun _ hk => h _ ((show _ ≤ i from hk).trans hi)

theorem AllPhases.back {U : Set G} {a : TaggedArc m P} (h : AllPhases U a) (i : Nat) (hi : i≤a.path.n) :
    AllPhases U (a.back i hi) := by
  intro k hk
  change k≤a.path.n-i at hk
  exact h (i+k) (by omega)

theorem AllPhases.reverse {U : Set G} {a : TaggedArc m P} (h : AllPhases U a) :
    AllPhases U a.reverse :=
  fun k _ => h (a.path.n-k) (Nat.sub_le ..)

private theorem clear_direction (a : TaggedArc m P) (u : Coset P) (i : Nat) (hi : i≤a.path.n) :
    ((a.front i hi).reverse.avoids u) ∨ (a.back i hi).avoids u := by
  classical
  by_cases h : (a.front i hi).avoids u
  · exact .inl ((a.front i hi).avoids_reverse _ h)
  · obtain ⟨k,hk,tag⟩ := (show ∃k<(a.front i hi).path.n,(a.front i hi).tag k=some u by simpa [TaggedArc.avoids] using h)
    change k < i at hk
    right
    intro j hj eq
    change j<a.path.n-i at hj
    have same := a.unique_tag u (i:=k) (j:=i+j) (by omega) (by omega) tag eq
    omega

omit [GroupLaw G] in
private theorem prefix_bound {D O : Distance G} (a : Arc D) (B k : Nat)
    (steps : ∀i<k,O.d (a.v i) (a.v (i+1))≤B) :
    O.d a.first (a.v k)≤B*k := by
  induction k with
  | zero => simp [Arc.first,O.refl]
  | succ k ih =>
    exact (O.triangle _ (a.v k) _).trans ((Nat.add_le_add (ih (fun _ h => steps _ (by omega))) (steps _ (by omega))).trans_eq (Nat.mul_succ ..).symm)

theorem bridge_near [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i)
    (n R : Nat) : ∃M : Nat,∀ U : Set G,∀h : TaggedArc m P,h.path.n≤R →
    h.path.last∈U → ReturnRoutes m P U h.path.first h.path.last n → ∃z∈U,(wordDistance m).d h.path.first z≤M := by
  classical
  let O := wordDistance m
  obtain ⟨B,ent⟩ := bridge_entry C Q hyp qc am n
  refine ⟨B*(R+1),?_⟩
  intro U h len end_ route
  let long (i : Nat) := i<h.path.n ∧ B<O.d (h.path.v i) (h.path.v (i+1))
  by_cases hit : ∃i,long i
  · let k := Nat.find hit
    obtain ⟨hk,big⟩ := Nat.find_spec hit
    change k<h.path.n at hk
    obtain ⟨z,hz,near⟩ := ent U h route k hk big
    have before := prefix_bound (O:=O) h.path B k (fun j hj => Nat.le_of_not_gt (fun large => Nat.find_min hit hj ⟨by omega,large⟩))
    exact ⟨z,hz,(O.triangle _ (h.path.v k) _).trans ((Nat.add_le_add before near).trans ((Nat.mul_succ ..).ge.trans (Nat.mul_le_mul_left _ (by omega))))⟩
  · refine ⟨_,end_,(prefix_bound (O:=O) h.path B h.path.n ?_).trans (Nat.mul_le_mul_left _ (by omega))⟩
    exact fun i hi => Nat.le_of_not_gt (fun large => hit ⟨i,hi,large⟩)

def PhaseSet (a : TaggedArc m P) : Set G := {z | ∃j≤a.path.n,a.path.v j=z}

theorem phase_triangles [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃M : Nat,∀ a b c : TaggedArc m P,a.path.first=b.path.first → a.path.last=c.path.first →
      b.path.last=c.path.last → ∀i≤a.path.n,∃z∈PhaseSet b ∪ PhaseSet c,(wordDistance m).d (a.path.v i) z≤M := by
  classical
  obtain ⟨δ,hyper⟩ := coned_hyperbolic m C Q hyp P qc
  obtain ⟨M,near⟩ := bridge_near C Q hyp qc am 2 (2*δ)
  refine ⟨M,?_⟩
  intro a b c start end1 end2 i hi
  let U := PhaseSet b ∪ PhaseSet c
  have bp : AllPhases U b := fun j hj => Or.inl ⟨j,hj,rfl⟩
  have cp : AllPhases U c := fun j hj => Or.inr ⟨j,hj,rfl⟩
  have aux (q : G) (hq : q∈U) (close : (electricDistance m P).d (a.path.v i) q≤2*δ)
      (left : ∃s : List (TaggedArc m P),Chain a.path.first q s ∧ s.length≤2 ∧ ∀v∈s,AllPhases U v)
      (right : ∃s : List (TaggedArc m P),Chain a.path.last q s ∧ s.length≤2 ∧ ∀v∈s,AllPhases U v) :
      ∃z∈U,(wordDistance m).d (a.path.v i) z≤M := by
    obtain ⟨p,p0,p1,plen⟩ := electric_geodesic m P (a.path.v i) q
    obtain ⟨h,eq⟩ := supply p
    obtain rfl : p=h.path := eq.symm
    have routes : ReturnRoutes m P U h.path.first h.path.last 2 := by
      intro u
      rcases clear_direction a u i hi with e|e
      · obtain ⟨s,hc,len,ha⟩ := left
        exact ⟨(a.front i hi).reverse,by simp [p0],e,s,by simpa [p1] using hc,len,ha⟩
      · obtain ⟨s,hc,len,ha⟩ := right
        exact ⟨a.back i hi,by simp [p0],e,s,by simpa [p1] using hc,len,ha⟩
    simpa [p0] using near U h (plen.le.trans close) (by rwa [p1]) routes
  rcases triangle_near δ hyper a.path b.path c.path start end1 end2 i hi with ⟨j,hj,close⟩|⟨j,hj,close⟩
  · apply aux _ (bp j hj) close
    · exact ⟨[b.front j hj],by simp [Chain,start],by simp,by simpa using bp.front j hj⟩
    · refine ⟨[c,(b.back j hj).reverse],by simp [Chain,end1,end2],by simp,?_⟩
      simpa using And.intro cp (bp.back j hj).reverse
  · apply aux _ (cp j hj) close
    · refine ⟨[b,(c.back j hj).reverse],by simp [Chain,start,end2],by simp,?_⟩
      simpa using And.intro bp (cp.back j hj).reverse
    · exact ⟨[c.front j hj],by simp [Chain,end1],by simp,by simpa using cp.front j hj⟩

#print axioms phase_triangles
end WellNestedWordProblem.CubicalGeometry.Depth
