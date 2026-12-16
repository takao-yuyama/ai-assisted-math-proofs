import WNGeometryGeodesicEdgeCheckpoints

/-! Quasiconvex pieces along a finite tree path give a uniform
bound on the corresponding ambient geodesic. The argument
uses the order of the edge cuts and bounded mutual projections. -/
namespace WellNestedWordProblem.Geometry.Transverse

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
variable {V : Type} {D : Distance V}

theorem geodesic_near_quasiconvex_pieces_along_edge_chain
    (geo : Geodesic D) (C Q K B M J : ℕ) (hyp : Rips.FourPoint D C)
    (P A : ℕ → Set V) (n : ℕ) (p : Arc D)
    (qP : ∀ i≤n,SetConvex D (P i) K) (qA : ∀ i<n,SetConvex D (A i) Q)
    (overlap : ∀ i,i+1<n → ∀ u∈A (i+1), ∀ v∈A (i+1),
      NearSet D (A i) u (Q+12*C+Q+1) → NearSet D (A i) v (Q+12*C+Q+1) → D.d u v≤B)
    (atStart : p.first∈P 0) (atEnd : p.last∈P n)
    (meetsSource : ∀ i<n,(A i∩P i).Nonempty)
    (meetsTarget : ∀ i<n,(A i∩P (i+1)).Nonempty)
    (consecutive : ∀ i<n,∀ z∈A i,NearSet D (P i) z (Q+6*C+1+K) → NearSet D (P (i+1)) z J)
    (t : ℕ → ℕ) (t₀ : t 0=0)
    (ordered : ∀ i<n,t i≤t (i+1)) (limit : ∀ i≤n,t i≤p.n)
    (cross : ∀ i<n,NearSet D (A i) (p.v (t (i+1))) M) :
    let R := 3*M+C+(max (2*(Q+8*C+1)) (max B (2*(Q+12*C+Q+1)))+Q+6*C+1)+max (Q+6*C+1+K) J
    ∀ k≤p.n,∃ i≤n,NearSet D (P i) (p.v k) (3*R+C+K) := by
  classical
  let R := 3*M+C+(max (2*(Q+8*C+1)) (max B (2*(Q+12*C+Q+1)))+Q+6*C+1)+max (Q+6*C+1+K) J
  let a (i : ℕ) (hi : i<n) := Arc.window p (t i) (t (i+1)) (ordered i hi) (limit _ (by omega))
  have checkpoints (i : ℕ) (hi : i<n) : ∃ j≤p.n,
      NearSet D (P i) (p.v j) R ∧ NearSet D (P (i+1)) (p.v j) R := by
    let S := if i=0 then ({p.first} : Set V) else A (i-1)
    have qS : SetConvex D S Q := by
      by_cases zero : i=0
      · simpa only [S,ite_eq_left zero] using (singleton_path_quasiconvex (D:=D) p.first Q)
      · simpa only [S,ite_eq_right zero] using qA (i-1) (by omega)
    have meet : (S∩P i).Nonempty := by
      by_cases zero : i=0
      · subst i
        exact ⟨p.first,by simp [S],atStart⟩
      · have eq : i-1+1=i := Nat.sub_add_cancel (by omega)
        have reads : S=A (i-1) := ite_eq_right zero
        rw [reads]
        exact (congrArg P eq) ▸ meetsTarget (i-1) (by omega)
    have separated (u : V) (hu : u∈A i) (v : V) (hv : v∈A i)
        (nu : NearSet D S u (Q+12*C+Q+1)) (nv : NearSet D S v (Q+12*C+Q+1)) :
        D.d u v≤max B (2*(Q+12*C+Q+1)) := by
      by_cases zero : i=0
      · obtain ⟨x,hx,dx⟩ := nu
        obtain ⟨y,hy,dy⟩ := nv
        have xRead : x=p.first := by simpa [S,zero] using hx
        have yRead : y=p.first := by simpa [S,zero] using hy
        rw [xRead] at dx
        rw [yRead,D.symm] at dy
        apply (D.triangle u p.first v).trans
        exact (by omega : D.d u p.first + D.d p.first v≤2*(Q+12*C+Q+1)).trans (le_max_right ..)
      · have pred : i-1+1=i := Nat.sub_add_cancel (by omega)
        have h := overlap (i-1) (by omega)
        rw [pred] at h
        have nU : NearSet D (A (i-1)) u (Q+12*C+Q+1) := by simpa only [S,ite_eq_right zero] using nu
        have nV : NearSet D (A (i-1)) v (Q+12*C+Q+1) := by simpa only [S,ite_eq_right zero] using nv
        exact (h u hu v hv nU nV).trans (le_max_left ..)
    have endNear : NearSet D (A i) (a i hi).last M :=
      (Arc.window_last p (t i) (t (i+1)) _ _).symm ▸ cross i hi
    have startNear : NearSet D S (a i hi).first M := by
      rw [show (a i hi).first=p.v (t i) from Arc.window_first ..]
      by_cases zero : i=0
      · subst i
        rw [t₀]
        exact ⟨p.first,by simp [S],(D.refl _).le.trans (Nat.zero_le _)⟩
      · have eq : i-1+1=i := Nat.sub_add_cancel (by omega)
        have near := cross (i-1) (by omega)
        rw [eq] at near
        simpa only [S,ite_eq_right zero] using near
    obtain ⟨k,kLen,left,right⟩ := near_intersection_checkpoint geo C Q K
      (max B (2*(Q+12*C+Q+1))) M J hyp (qA i hi) qS (qP i hi.le) separated
      meet (meetsSource i hi) (consecutive i hi) (a i hi) startNear endNear
    have nk : (a i hi).n=t (i+1)-t i := rfl
    have absIndex : t i+k≤p.n := by
      rw [nk] at kLen
      have end_ := limit (i+1) (by omega)
      have start_ := ordered i hi
      omega
    obtain ⟨u,hu,du⟩ := left
    obtain ⟨v,hv,dv⟩ := right
    exact ⟨t i+k,absIndex,⟨u,hu,du⟩,⟨v,hv,dv⟩⟩
  choose site bound left right using checkpoints
  let here (i : ℕ) : ℕ := if hi : i<n then site i hi else 0
  have limit' (i : ℕ) (hi : i<n) : here i≤p.n := by simpa [here,hi] using bound i hi
  have atLeft (i : ℕ) (hi : i<n) : NearSet D (P i) (p.v (here i)) R := by
    simpa [here,hi] using left i hi
  have atRight (i : ℕ) (hi : i<n) : NearSet D (P (i+1)) (p.v (here i)) R := by
    simpa [here,hi] using right i hi
  exact geodesic_near_union_of_ordered_pieces geo C K R hyp P n qP p
    ⟨p.first,atStart,by rw [D.refl];omega⟩ ⟨p.last,atEnd,by rw [D.refl];omega⟩
    here limit' atLeft atRight

end WellNestedWordProblem.Geometry.Transverse

#print axioms WellNestedWordProblem.Geometry.Transverse.geodesic_near_quasiconvex_pieces_along_edge_chain
