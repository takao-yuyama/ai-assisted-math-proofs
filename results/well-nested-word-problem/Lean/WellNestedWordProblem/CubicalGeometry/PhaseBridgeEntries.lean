import WellNestedWordProblem.CubicalGeometry.PeripheralEdgeNear

/-! A short electric bridge from a phase vertex to another side of
a geodesic polygon. Every long peripheral jump of the bridge must
meet a phase vertex in the return side, since one of the two
directions out of the initial phase avoids its tag. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

def AllPhases (U : Set G) (a : TaggedArc m P) : Prop := ∀i≤a.path.n,a.path.v i∈U

theorem TaggedArc.front_clear (a : TaggedArc m P) (u : Coset P) (i : Nat) (hi : i<a.path.n) (tag : a.tag i=some u) :
    (a.front i hi.le).avoids u := by
  intro k hk e
  change k < i at hk
  exact (Nat.ne_of_lt hk) (a.unique_tag u (by omega) hi e tag)

theorem TaggedArc.back_clear (a : TaggedArc m P) (u : Coset P) (i : Nat) (hi : i<a.path.n) (tag : a.tag i=some u) :
    (a.back (i+1) hi).avoids u := by
  intro k hk e
  change k<a.path.n-(i+1) at hk
  change a.tag ((i+1)+k)=some u at e
  have eq := a.unique_tag u (by omega) hi e tag
  omega

private theorem first_entry (U : Set G) (u : Coset P) {x y : G} (s : List (TaggedArc m P))
    (chain : Chain x y s) (inside : ∀a∈s,AllPhases U a) :
    (∀a∈s,a.avoids u) ∨ ∃z∈U,z∈carrier P u ∧ ∃t : List (TaggedArc m P),
      Chain x z t ∧ (∀a∈t,a.avoids u) ∧ t.length≤s.length := by
  classical
  induction s generalizing x with
  | nil => exact Or.inl (by simp)
  | cons a s ih =>
    obtain ⟨start,tail⟩ := chain
    by_cases miss : a.avoids u
    · rcases ih tail (fun z hz => inside _ (List.mem_cons_of_mem a hz)) with safe|⟨z,hz,hu,t,path,clear,len⟩
      · exact Or.inl (fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ miss) (safe d))
      · exact Or.inr ⟨z,hz,hu,a::t,⟨start,path⟩,fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ miss) (clear d),by simp; omega⟩
    · obtain ⟨k,hk,tag⟩ := (show ∃k<a.path.n,a.tag k=some u by simpa [TaggedArc.avoids] using miss)
      have edge := a.step k hk
      rw [tag] at edge
      refine Or.inr ⟨a.path.v k,inside a List.mem_cons_self k hk.le,edge.1,[a.front k hk.le],⟨start,rfl⟩,?_,by simp⟩
      exact fun d hd => List.mem_singleton.mp hd ▸ a.front_clear u k hk tag

/-- The return route starts with a u-avoiding side based at p. Its
remaining at most n sides have all their phase vertices in U. -/
def ReturnRoutes (m : Marking ev) (P : I→Subgroup G) (U : Set G) (p q : G) (n : Nat) : Prop :=
  ∀u : Coset P,∃e : TaggedArc m P,e.path.first=p ∧ e.avoids u ∧ ∃s : List (TaggedArc m P),
    Chain e.path.last q s ∧ s.length≤n ∧ ∀a∈s,AllPhases U a

theorem bridge_entry [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i)
    (n : Nat) : ∃B : Nat,∀ U : Set G,∀h : TaggedArc m P,ReturnRoutes m P U h.path.first h.path.last n →
    ∀k<h.path.n,B<(wordDistance m).d (h.path.v k) (h.path.v (k+1)) →
    ∃z∈U,(wordDistance m).d (h.path.v k) z≤B := by
  classical
  obtain ⟨M,cap⟩ := isolated_side C Q hyp qc am (n+3)
  refine ⟨max 1 M,?_⟩
  intro U h route k hk big
  have step := h.step k hk
  cases tag : h.tag k with
  | none =>
    rw [tag] at step
    exact (Nat.not_lt_of_ge (step.trans (Nat.le_max_left ..)) big).elim
  | some u =>
    rw [tag] at step
    obtain ⟨e,src,safe,s,path,len,inside⟩ := route u
    let a := (h.front k hk.le).reverse
    let b := (h.back (k+1) hk).reverse
    have ca : a.avoids u := (h.front k hk.le).avoids_reverse u (h.front_clear u k hk tag)
    have cb : b.avoids u := (h.back (k+1) hk).avoids_reverse u (h.back_clear u k hk tag)
    have start : a.path.first=h.path.v k := by simp [a]
    have next : e.path.first=a.path.last := by simpa [a] using src
    rcases first_entry U u s path inside with clear|⟨z,hz,hu,t,ct,ok,count⟩
    · have cbeg : b.path.first=h.path.last := by simp [b]
      have cend : b.path.last=h.path.v (k+1) := by simp [b]
      have walk : Chain (h.path.v k) (h.path.v (k+1)) (a::e::(s++[b])) :=
        ⟨start,next,(chain_append ..).mpr ⟨_,path,cbeg,cend⟩⟩
      have bound := cap u _ _ step.1 step.2 _ walk (by
        intro v hv
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|hv|rfl
        · exact ca
        · exact safe
        · exact clear _ hv
        · exact cb) (by simp; omega)
      exact (Nat.not_lt_of_ge (bound.trans (Nat.le_max_right ..)) big).elim
    · have walk : Chain (h.path.v k) z (a::e::t) := ⟨start,next,ct⟩
      refine ⟨z,hz,(cap u _ _ step.1 hu _ walk ?_ (by simp; omega)).trans (Nat.le_max_right ..)⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|v1
      · exact ca
      rcases List.mem_cons.mp v1 with rfl|v2
      · exact safe
      exact ok _ v2

#print axioms bridge_entry
end WellNestedWordProblem.CubicalGeometry.Depth
