import WNBoundaryHeightAscent
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Filter Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem reached_off_pole (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (c:Nat→G) (b:G→Int) (limit:HeightLimit (wordDistance m) 1 c b)
    (lip:∀u v:G,b u-b v≤((wordDistance m).d u v:Int)) (r:Ray (wordDistance m) (1:G))
    (down:∀i,b (r.pt i)=-(i:Int)) (x:G) (zero:b x=0) (eq:∀n,(wordDistance m).d (c n) x=(wordDistance m).d (c n) 1) :
    ∃p:Boundary (wordDistance m) (1:G),p≠point r ∧ ReachesRay (wordDistance m) b (4*C) x p := by
  let O := wordDistance m
  obtain ⟨v,near,iso,up⟩ := ascending_ray m C hyp unb c b limit x eq
  obtain ⟨p,K,track⟩ := tracks_from_origin m C hyp v iso
  have start : HighWalk O b (4*C) x (v 0) := high_connector m b _ lip (by omega)
  have between (i:Nat) : HighWalk O b (4*C) (v 0) (v i) := by
    apply walk_range v (Nat.zero_le _)
    · intro j _ _; rw [up]; omega
    · intro j _ _
      rw [iso j (j+1) (by omega)]; omega
  refine ⟨p,?_,K,?_⟩
  · intro e
    have same : Same (repr p) r := Quotient.exact (s:=equivalence O 1) ((point_repr p).trans e)
    let i := K+2*C+1
    have rep := uniform_same C hyp (repr p) r same i
    have l := lip (v i) (r.pt i); rw [up,down] at l
    have t := O.triangle (v i) ((repr p).pt i) (r.pt i)
    have tr := track i
    change O.d _ _≤K at tr
    change O.d _ _≤2*C at rep
    change (i:Int)-(-(i:Int))≤(O.d _ _:Int) at l
    have total : 2*(i:Int)≤K+2*(C:Int) := by omega
    dsimp [i] at total; omega
  · intro i hi
    apply (start.trans (between i)).trans
    apply high_connector m b _ lip
    have h := track i; rw [up]; omega

private theorem puncture_partition (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (r:Ray (wordDistance m) (1:G)) (S:Boundary (wordDistance m) (1:G)→Prop)
    (loc:∀p,p≠point r → ∃k:Nat,∀q,Close p q k → (S p ↔ S q))
    {p q:Boundary (wordDistance m) (1:G)} (hp:p≠point r) (hq:q≠point r) (yes:S p) (no:¬S q) :
    ¬IsPreconnected ({point r}ᶜ:Set (Boundary (wordDistance m) (1:G))) := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : T2Space X := hausdorff_boundary m C hyp
  let Y:Set X := {point r}ᶜ
  have openY:IsOpen Y := isClosed_singleton.isOpen_compl
  have opened (P:X→Prop) (fixed:∀a∈Y,∃j:Nat,∀z,Close a z j → (P a ↔ P z)) :
      IsOpen {a:X | a∈Y ∧ P a} := by
    intro a ha
    obtain ⟨j,hj⟩ := fixed a ha.1
    obtain ⟨k,hk⟩ := openY a ha.1
    refine ⟨max j k,fun z h=>⟨hk z (both_mono (Nat.le_max_right ..) h),
      (hj z (both_mono (Nat.le_max_left ..) h)).mp ha.2⟩⟩
  let U:Set X := {a | a∈Y ∧ S a}
  let V:Set X := {a | a∈Y ∧ ¬S a}
  have opU:IsOpen U := opened S loc
  have opV:IsOpen V := opened (fun a=>¬S a) (fun a ha=>by
    obtain ⟨k,h⟩ := loc a ha; exact ⟨k,fun z close=>(h z close).not⟩)
  intro conn
  have into : Y⊆U := conn.subset_left_of_subset_union opU opV (Set.disjoint_left.mpr (fun _ h k=>k.2 h.2))
    (fun a h=>by by_cases c:S a; exact Or.inl ⟨h,c⟩; exact Or.inr ⟨h,c⟩) ⟨p,hp,hp,yes⟩
  exact no (into hq).2

/-- The obstruction to uniform annular detours in a one-ended
hyperbolic Cayley graph is a global cut point of its ordinary boundary. -/
theorem global_cut_of_failed_detours (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (ends:OneEnded ev) (fails:¬AnnularPaths (wordDistance m) 1 (4*C)) :
    ∃p:Boundary (wordDistance m) (1:G),¬IsPreconnected ({p}ᶜ:Set (Boundary (wordDistance m) (1:G))) := by
  classical
  let O := wordDistance m
  obtain ⟨z,c,bad⟩ := escaping_centers m C hyp unb ends fails
  obtain ⟨b,zero,other,limit,lip,blocked⟩ := heights_of_samples m (4*C) z c (fun n=>(bad n).2)
  obtain ⟨r,down,up⟩ := height_pole m C hyp c (fun n=>(bad n).1) b limit
  obtain ⟨p,hp,yes⟩ := reached_off_pole m C hyp unb c b limit lip r down 1 zero (fun _=>rfl)
  obtain ⟨q,hq,reached⟩ := reached_off_pole m C hyp unb c b limit lip r down z other (fun n=>(bad n).2.1.symm)
  have no : ¬ReachesRay O b (4*C) 1 q := by
    rintro ⟨N,atOrigin⟩
    obtain ⟨M,atZ⟩ := reached
    have path := (atOrigin (max N M) (Nat.le_max_left ..)).trans (high_reverse (atZ (max N M) (Nat.le_max_right ..)))
    exact blocked (walk_coordinates path)
  exact ⟨point r,puncture_partition m C hyp r _ (reaches_locally_constant m C (4*C) hyp b lip r up 1) hp hq yes no⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.global_cut_of_failed_detours
