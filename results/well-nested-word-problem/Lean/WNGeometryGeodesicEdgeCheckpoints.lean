import WNGeometryGeodesicThroughPieces

/-! From an ordered list of edge cosets visited by a geodesic,
extract near points in the common supports of the adjacent
pieces. The local radius does not grow with the length of the list. -/
namespace WellNestedWordProblem.Geometry.Transverse

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {V : Type} {D : Distance V}

theorem near_intersection_checkpoint (geo : Geodesic D) (C Q K B M J : ℕ)
    (hyp : Rips.FourPoint D C) {A S P P' : Set V}
    (qA : SetConvex D A Q) (qS : SetConvex D S Q) (qP : SetConvex D P K)
    (overlap : ∀ u∈A, ∀ v∈A, (∃ x∈S,D.d u x≤Q+12*C+Q+1) →
      (∃ y∈S,D.d v y≤Q+12*C+Q+1) → D.d u v≤B)
    (startP : (S∩P).Nonempty) (endP : (A∩P).Nonempty)
    (transfer : ∀ z∈A,NearSet D P z (Q+6*C+1+K) → NearSet D P' z J)
    (a : Arc D) (atS : NearSet D S a.first M) (atA : NearSet D A a.last M) :
    let R := 3*M+C+(max (2*(Q+8*C+1)) B+Q+6*C+1)+max (Q+6*C+1+K) J
    ∃ i≤a.n,NearSet D P (a.v i) R ∧ NearSet D P' (a.v i) R := by
  obtain ⟨s,hsS,hsP⟩ := startP
  obtain ⟨a₀,haA,haP⟩ := endP
  obtain ⟨z,hz,closest⟩ := nearest A ⟨a₀,haA⟩ s
  obtain ⟨c,fromC,toC,_⟩ := geo s a₀
  obtain ⟨i,iLen,hit⟩ := nearest_point_near_joining_arc geo C Q hyp A qA c (toC ▸ haA) hz
    (fromC ▸ closest)
  have nearP : NearSet D P z (Q+6*C+1+K) := near_set_of_near_point hit
    (qP c (fromC ▸ hsP) (toC ▸ haP) i iLen)
  have nearP' := transfer z hz nearP
  obtain ⟨x,hx,mx⟩ := atS
  obtain ⟨y,hy,my⟩ := atA
  obtain ⟨b,fromB,toB,_⟩ := geo x y
  obtain ⟨j,jLen,window⟩ := fixed_edge_projection_visits_joining_arc geo C Q Q B hyp
    qA qS overlap b (fromB ▸ hx) (toB ▸ hy) hz hsS closest
  have nearStart : D.d b.first a.first≤M := by rw [fromB,D.symm]; exact mx
  have nearEnd : D.d b.last a.last≤M := by rw [toB,D.symm]; exact my
  obtain ⟨k,kLen,near⟩ := close_arcs C hyp b a M nearStart nearEnd j jLen
  have toZ : D.d (a.v k) z≤3*M+C+(max (2*(Q+8*C+1)) B+Q+6*C+1) := by
    rw [D.symm z (b.v j)] at window
    rw [D.symm (b.v j) (a.v k)] at near
    exact (D.triangle _ (b.v j) _).trans (Nat.add_le_add near window)
  obtain ⟨u,hu,du⟩ := nearP
  obtain ⟨v,hv,dv⟩ := nearP'
  exact ⟨k,kLen,near_set_of_near_point toZ ⟨u,hu,du.trans (le_max_left ..)⟩,
    near_set_of_near_point toZ ⟨v,hv,dv.trans (le_max_right ..)⟩⟩

theorem singleton_path_quasiconvex (x : V) (Q : ℕ) :
    SetConvex D ({x} : Set V) Q := by
  intro p first last i bound
  have atFirst := Set.mem_singleton_iff.mp first
  have atLast := Set.mem_singleton_iff.mp last
  have len : p.n=0 := by rw [←p.endpoints,atFirst,atLast,D.refl]
  have iZero : i=0 := by omega
  have read : p.v i=x := by rw [iZero];exact atFirst
  exact ⟨x,rfl,by rw [read,D.refl];omega⟩

end WellNestedWordProblem.Geometry.Transverse

#print axioms WellNestedWordProblem.Geometry.Transverse.near_intersection_checkpoint
