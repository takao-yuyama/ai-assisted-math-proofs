import WNSurfaceGraphBoundaryPackets
import WNSurfaceGraphPlanarCovers
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {G H X:Type} [Group G] [Group H]

theorem attains_table (r:G→H→Prop) {n:ℕ} (g:Fin n→G) (y:Fin n→H) (ok:∀i,r (g i) (y i)) :
    Attains r (List.ofFn g) (List.ofFn y).prod := by
  induction n with
  | zero=>rfl
  | succ k ih=>
    simp only [List.ofFn_succ,List.prod_cons]
    exact ⟨y 0,_,ok 0,ih _ _ (fun i=>ok i.succ),rfl⟩

private theorem ord_period (x:H) (d:ℕ) (period:∀n:ℕ,x^n=1 ↔ d∣n) : orderOf x=d := by
  have dvd (n:ℕ) : orderOf x∣n ↔ d∣n := orderOf_dvd_iff_pow_eq_one.trans (period n)
  exact Nat.dvd_antisymm ((dvd d).mpr dvd_rfl) ((dvd _).mp dvd_rfl)

/-- Three or more arbitrarily prescribed large periods can have product one. -/
theorem planar_packet (n:ℕ) (d:G→ℕ) (g:Fin (n+3)→G) (large:∀i,2<d (g i)) :
    ∃(Q:Type) (_:Group Q) (_:Finite Q),Attains (Graded d) (List.ofFn g) (1:Q) := by
  let k:=d∘g
  obtain ⟨p,hp,_,dvd⟩:=Degree.common_prime k (fun i=>by have:=large i; dsimp [k,Function.comp_def]; omega)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨units,orders⟩:=Degree.roots_of_orders p k dvd
  let z (i:Fin (n+3)) := (units i : ZMod p)
  let Y:=Degree.pair (Degree.polygon n) z
  refine ⟨Equiv.Perm (Fin (n+3)→ZMod p),inferInstance,inferInstance,?_⟩
  have target:=Degree.cycle_rel n z
  change (List.ofFn Y).prod=1 at target
  rw [←target]; apply attains_table
  intro i
  apply ord_period
  intro m
  rw [Degree.exact_period (Degree.polygon n) z i (units i).ne_zero (Degree.unequal_inverse _ (by rw [orders]; exact large i))]
  exact (Degree.coe_period (units i) m).trans (by rw [orders]; rfl)

/-- One commutator supplies a product of elements of arbitrarily prescribed periods. -/
theorem handle_packet (w:Word X) (h:Quadratic w) (essential:value FreeGroup.of w≠1)
    (d:G→ℕ) (p:List G) (pos:∀x∈p,0<d x) :
    ∃(Q:Type) (_:Group Q) (_:Finite Q) (f:X→Q),Attains (Graded d) p (value f w) := by
  let k (i:Fin p.length) := d (p.get i)
  letI (i:Fin p.length) : NeZero (k i) := ⟨(pos _ (List.get_mem ..)).ne'⟩
  let Q:=Equiv.Perm (Degree.Deck k ⊕ Degree.Deck k)
  let u:=Degree.direction k
  let z:= (List.ofFn u).prod
  obtain ⟨f,hit⟩:=arbitrary_handle (H:=Q) w h essential (Degree.shift z 1) (Degree.exchange _)
  refine ⟨Q,inferInstance,inferInstance,f,?_⟩
  rw [hit,Degree.cross_shift]
  have eq : Degree.diag z=(List.ofFn (Degree.diag∘u)).prod := by simp [z,map_list_prod,List.map_ofFn]
  rw [eq]
  have hit' := attains_table (Graded d) p.get (Degree.diag∘u) (fun i=>
    (orderOf_injective Degree.diag Degree.faithful (u i)).trans (ord_period _ _ (Degree.periodic k i)))
  simpa only [List.ofFn_get] using hit'

structure Grade (G:Type) [Group G] where
  size:G→ℕ
  conj:∀s x:G,size (s*x*s⁻¹)=size x
  inv:∀x:G,size x⁻¹=size x

theorem Grade.stable (d:Grade G) {x y:G} (h:Conjugate x y) : d.size x=d.size y := by
  obtain ⟨s,rfl⟩:=h; exact d.conj .. 

theorem flat_packet (d:Grade G) (p:List G) (live:∀x∈p,x≠1)
    (large:∀x∈p,2<d.size x) (old:Attains (fun s u=>Conjugate u s) p (1:G)) :
    ∃(Q:Type) (_:Group Q) (_:Finite Q),Attains (Graded d.size) p (1:Q) := by
  rcases p with _|⟨a,p⟩
  · exact ⟨PUnit,inferInstance,inferInstance,rfl⟩
  rcases p with _|⟨b,p⟩
  · obtain ⟨s,eq⟩:=(attains_single _ _ _).mp old
    have := congrArg (fun x=>s⁻¹*x*s) eq
    exact ((live a (by simp)) (by simpa [mul_assoc] using this.symm)).elim
  rcases p with _|⟨c,p⟩
  · obtain ⟨u,v,hu,hv,mul⟩:=old
    have vb:Conjugate v b:=(attains_single (fun s u:G=>Conjugate u s) b v).mp hv
    have eq:v=u⁻¹:=eq_inv_of_mul_eq_one_left (mul_eq_one_comm.mp mul.symm)
    have sizes : d.size b=d.size a := (d.stable vb).symm.trans (by rw [eq,d.inv,d.stable hu])
    let D:=d.size a
    letI : NeZero D:=⟨by have:=large a (by simp); dsimp [D]; omega⟩
    let k (_:Fin 1):=D
    let K:=Degree.Deck k
    let x:K:=Degree.direction k 0
    have ord : orderOf x=D := ord_period _ _ (Degree.periodic k 0)
    refine ⟨K,inferInstance,inferInstance,x,x⁻¹,ord,(attains_single _ _ _).mpr ?_,by simp⟩
    exact (orderOf_inv x).trans (ord.trans sizes.symm)
  · let s:=a::b::c::p
    let g : Fin (p.length+3)→G := s.get
    have table : List.ofFn g=s := List.ofFn_get s
    change ∃(Q:Type) (_:Group Q) (_:Finite Q),Attains (Graded d.size) s (1:Q)
    rw [←table]
    exact planar_packet p.length d.size g (fun i=>large _ (List.get_mem ..))

#print axioms flat_packet
#print axioms handle_packet
end WellNestedWordProblem.SurfaceGraph.Polygon
