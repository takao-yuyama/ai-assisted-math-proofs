import WNGeometryWallQuasiconvexity

/-! The halfspaces cut out by the Rips exterior components are
quasiconvex in the ordinary word metric, on both sides of every wall. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem thick_arc (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (S:Set G)
    (Q:Nat) (qc:SetConvex (wordDistance m) S Q) (R:Nat) (a:Arc (wordDistance m))
    (beginning:∃x∈S,(wordDistance m).d a.first x≤R) (ending:∃y∈S,(wordDistance m).d a.last y≤R)
    (i:Nat) (hi:i≤a.n) : ∃x∈S,(wordDistance m).d (a.v i) x≤3*R+C+Q := by
  obtain ⟨x,hx,dx⟩ := beginning
  obtain ⟨y,hy,dy⟩ := ending
  obtain ⟨b,bx,by',_⟩ := OrdinaryHyperbolicity.geodesic m x y
  obtain ⟨j,hj,dj⟩ := close_arcs C hyp a b R (bx ▸ dx) (by' ▸ dy) i hi
  obtain ⟨v,hv,dist⟩ := qc b (bx ▸ hx) (by' ▸ hy) j hj
  exact ⟨v,hv,((wordDistance m).triangle ..).trans (Nat.add_le_add dj dist)⟩

private theorem switch (p:Nat→Prop) (i j:Nat) (ij:i ≤ j) (diff:¬(p i ↔ p j)) :
    ∃l,i ≤ l ∧ l < j ∧ ¬(p l ↔ p (l+1)) := by
  induction j,ij using Nat.le_induction with
  | base => exact False.elim (diff Iff.rfl)
  | succ j le ih =>
    by_cases adjacent:p j↔p (j+1)
    · obtain ⟨l,il,lj,cut⟩ := ih (fun eq=>diff (eq.trans adjacent))
      exact ⟨l,il,by omega,cut⟩
    · exact ⟨j,le,by omega,adjacent⟩

theorem halfspace_convex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (K:Subgroup G) (P:Nat) (qc:IsQuasiconvex m K P) (U:Set G) (u:G) (inside:u∈U)
    (pres:∀h∈K,∀x,h*x∈U ↔ x∈U) (L:Nat)
    (cross:∀x y:G,(wordDistance m).d x y=1 → changes x y U → ∃h∈K,(wordDistance m).d x h≤L) :
    SetConvex (wordDistance m) U (3*L+C+P+(wordDistance m).d 1 u) := by
  let O := wordDistance m
  intro a a0 aN i hi
  by_cases inSide:a.v i∈U
  · exact ⟨_,inSide,by rw [O.refl]; omega⟩
  have pre : ¬(a.v 0∈U ↔ a.v i∈U) := fun f=>inSide (f.mp a0)
  have post : ¬(a.v i∈U ↔ a.v a.n∈U) := fun f=>inSide (f.mpr aN)
  obtain ⟨l,_,li,cutl⟩ := switch (fun j=>a.v j∈U) 0 i (Nat.zero_le _) pre
  obtain ⟨k,ik,kn,cutk⟩ := switch (fun j=>a.v j∈U) i a.n hi post
  have edge (j) (hj:j < a.n) : O.d (a.v j) (a.v (j+1))=1 := by rw [a.iso j (j+1) (by omega) (by omega)]; omega
  let t := (a.pre k (by omega)).post l (by change l≤k; omega)
  have t0 : t.first=a.v l := by simp [t,Arc.pre]
  have t1 : t.last=a.v k := by simp [t]
  have tv : t.v (i-l)=a.v i := by change a.v (l+(i-l))=a.v i; rw [Nat.add_sub_of_le li.le]
  obtain ⟨h,hh,near⟩ := thick_arc m C hyp (K:Set G) P qc L t
    (t0 ▸ cross _ _ (edge l (by omega)) cutl) (t1 ▸ cross _ _ (edge k kn) cutk)
    (i-l) (by change i-l≤k-l; omega)
  rw [tv] at near
  refine ⟨h*u,(pres h hh u).mpr inside,?_⟩
  have last : O.d h (h*u)=O.d 1 u := by
    have eq := MullerSchupp.CenterGeometry.dist_translate m.norm h 1 u
    change O.d (h*1) (h*u)=O.d 1 u at eq
    simpa only [mul_one] using eq
  exact (O.triangle ..).trans (Nat.add_le_add near last.le)

open Classical in
theorem outer_halfspaces (m:Marking ev) (C R:Nat) (pos:1≤R) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (P:Nat) (qH:IsQuasiconvex m H P) (hf:FreeSub H)
    (U:Set G) (gen:MullerSchupp.PathGrowth.FinitelyGenerated (SideStabilizer (·∈H) U))
    (non:∃x,Support (Subtype.val:RipsLetter m R→G) (fun t=>decide (t∈U)) x)
    (pool:List G) (cover:∀x,Support (Subtype.val:RipsLetter m R→G) (fun t=>decide (t∈U)) x →
      ∃k,SideStabilizer (·∈H) U k ∧ ∃b∈pool,x=k*b) :
    ∃Q,SetConvex (wordDistance m) U Q ∧ SetConvex (wordDistance m) Uᶜ Q := by
  classical
  let O := wordDistance m
  let K := sideGroup H U
  obtain ⟨S,conv⟩ := subgroup_quasiconvex m H K qH hf (fun _ h=>h.1) (mathlib_fg K gen)
  let L := (pool.map m.norm.len).sum
  have cross (x y:G) (len:O.d x y=1) (cut:changes x y U) : ∃h∈K,O.d x h≤L := by
    have support : Support (Subtype.val:RipsLetter m R→G) (fun t=>decide (t∈U)) x := by
      refine ⟨y,⟨⟨x⁻¹*y,len.le.trans pos⟩,by change y=x*(x⁻¹*y); group⟩,?_⟩
      intro eq; apply cut; simpa using eq
    obtain ⟨k,hk,b,hb,eq⟩ := cover x support
    refine ⟨k,hk,?_⟩
    rw [O.symm,eq]; change m.norm.len (k⁻¹*(k*b))≤L
    rw [inv_mul_cancel_left]; exact List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem hb)
  obtain ⟨x,y,edge,neq⟩ := non
  have ch : ¬(x∈U ↔ y∈U) := by intro eq; apply neq; simp [eq]
  have witness : ∃a∈U,∃b:G,b∉U := by
    by_cases hx:x∈U
    · exact ⟨x,hx,y,fun hy=>ch ⟨fun _=>hy,fun _=>hx⟩⟩
    · exact ⟨y,by by_contra hy; exact ch ⟨fun h=>(hx h).elim,fun h=>(hy h).elim⟩,x,hx⟩
  obtain ⟨u,hu,v,hv⟩ := witness
  have posS := halfspace_convex m C hyp K S conv U u hu (fun _ hh=>hh.2) L cross
  have negS := halfspace_convex m C hyp K S conv Uᶜ v hv
    (fun h hh x=>not_congr (hh.2 x)) L (fun x y len ch=>cross x y len (fun eq=>ch (not_congr eq)))
  refine ⟨3*L+C+S+O.d 1 u+O.d 1 v,?_,?_⟩
  · intro a b c i hi; obtain ⟨p,hp,d⟩ := posS a b c i hi; exact ⟨p,hp,d.trans (Nat.le_add_right ..)⟩
  · intro a b c i hi; obtain ⟨p,hp,d⟩ := negS a b c i hi; refine ⟨p,hp,d.trans ?_⟩; change 3*L+C+S+O.d 1 v≤_; omega

theorem orbit_halfspaces (m:Marking ev) (seeds:List (Set G))
    (conv:∀U∈seeds,∃Q,SetConvex (wordDistance m) U Q ∧ SetConvex (wordDistance m) Uᶜ Q) :
    ∃Q,∀U∈orbits seeds,SetConvex (wordDistance m) U Q := by
  classical
  choose radii both using (fun U:{U:Set G // U∈seeds}=>conv U U.property)
  let Q := (seeds.attach.map radii).sum
  refine ⟨Q,?_⟩
  rintro U ⟨A,mem,g,split⟩
  let ap : {U:Set G // U∈seeds} := ⟨A,mem⟩
  have cap : radii ap≤Q := List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem (by simp : ap∈seeds.attach))
  have shift (B:Set G) (h:SetConvex (wordDistance m) B (radii ap)) : SetConvex (wordDistance m) (shifted g B) Q := by
    have e : shifted g B=(g*·) '' B := by
      ext x; constructor
      · intro hx; exact ⟨g⁻¹*x,hx,by group⟩
      · rintro ⟨t,ht,rfl⟩; change g⁻¹*(g*t)∈B; simpa using ht
    rw [e]
    intro a b c i hi
    obtain ⟨p,hp,d⟩ := translate m B _ h g a b c i hi
    exact ⟨p,hp,d.trans cap⟩
  rcases split with rfl|rfl
  · exact shift A (both ap).1
  · exact shift Aᶜ (both ap).2

#print axioms outer_halfspaces
end WellNestedWordProblem.Geometry.Walls
