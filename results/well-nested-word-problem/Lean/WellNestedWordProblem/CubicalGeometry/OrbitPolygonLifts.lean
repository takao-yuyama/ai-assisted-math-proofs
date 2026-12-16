import WellNestedWordProblem.CubicalGeometry.StableProducts
namespace WellNestedWordProblem.CubicalGeometry.LinkProducts
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex MullerSchupp.CenterGeometry
attribute [local instance] Electric.Combing.toGroup
variable {G T I V:Type} [GroupLaw G] [MulAction G V] [Fintype I] {ev:T→G} {H:I→Subgroup G}
variable [DecidableEq (Coset H)] {F:Family H}

/-- The representatives of a closed quotient edge path can be moved
by kernel elements to form a closed edge path upstairs, with prescribed
initial vertex and with each edge in its original kernel orbit. -/
def PolygonsLift {G V:Type} [Group G] [MulAction G V] (E:SimpleGraph V) (N:Subgroup G) (M:ℕ):Prop:=
  ∀(n:ℕ),n≤M → ∀a b:ℕ→V,a n=a 0 →
    (∀i,i<n→E.Adj (a i) (b i)) → (∀i,i<n→∃k∈N,k•a (i+1)=b i) →
    ∃v:ℕ→V,v 0=a 0 ∧ v n=v 0 ∧ ∀i,i<n→∃k∈N,k•a i=v i ∧ k•b i=v (i+1)

/-- Finite edge representatives turn exact lifting of bounded
products into lifting of every quotient polygon of bounded length. -/
theorem polygon_control (m:Marking ev)
    (E:SimpleGraph V) (R:Finset V) (edges:∀a b,E.Adj a b→∃g:G,g•a∈R ∧ g•b∈R)
    (model:∀v:V,∃(j:I) (t:G),MulAction.stabilizer G v=(H j).map (MulAut.conj t).toMonoidHom)
    (M:ℕ) : ∃B:ℕ,∀{Q:Type} [Group Q] (π:G→*Q) (K:(i:I)→Subgroup (H i)),
      LiftProducts m H π K (3*M) B → PolygonsLift E π.ker M := by
  classical
  choose idx tau stab using model
  let send (x y:V):G:=if h:∃g:G,g•x=y then h.choose else 1
  have sends (x y:V) (ex:∃g:G,g•x=y):send x y•x=y:=by simpa [send,ex] using ex.choose_spec
  let cost (p:V×V):ℕ:=m.norm.len (send p.1 p.2*tau p.1)+1+m.norm.len (tau p.1)⁻¹
  let B:=(R×ˢR).sup cost
  refine ⟨M*B,?_⟩
  intro Q _ π K law n size a b cycle adjacency joins
  by_cases empty:n=0
  · subst n; exact ⟨a,rfl,rfl,fun i hi=>by omega⟩
  have existsReps (i:ℕ):∃s:G,i<n→s•a i∈R ∧ s•b i∈R := by
    by_cases small:i<n
    · obtain ⟨s,ha,hb⟩:=edges _ _ (adjacency i small); exact ⟨s,fun _=>⟨ha,hb⟩⟩
    · exact ⟨1,fun goal=>(small goal).elim⟩
  choose norm normed using existsReps
  let s (i:ℕ):=if i=n then norm 0 else norm i
  let A (i:ℕ):=s i•a i
  let Z (i:ℕ):=s i•b i
  have cl:A n=A 0:=by simp [A,s,cycle]
  have same:s n=s 0:=by simp [s]
  have rep (i:ℕ) (hi:i<n):A i∈R ∧ Z i∈R:=by simpa [A,Z,s,ne_of_lt hi] using normed i hi
  have nxt (i:ℕ) (hi:i<n):A (i+1)∈R:=by
    by_cases e:i+1=n
    · rw [e,cl]; exact (rep 0 (Nat.pos_of_ne_zero empty)).1
    · exact (rep _ (by omega)).1
  let r (i:ℕ):=send (A (i+1)) (Z i)
  let t (i:ℕ):=tau (A (i+1))
  have transport (i:ℕ) (hi:i<n):r i•A (i+1)=Z i := by
    obtain ⟨k,_,join⟩:=joins i hi
    apply sends
    exact ⟨s i*k*(s (i+1))⁻¹,by simp [A,Z,mul_smul,join]⟩
  have bound (k:ℕ) (hk:k≤n):slotCost m r t k≤k*B := by
    induction k with
    | zero=>simp [slotCost]
    | succ k ih=>
      have step:cost (A (k+1),Z k)≤B:=Finset.le_sup (f:=cost) (Finset.mem_product.mpr ⟨nxt k (by omega),(rep k (by omega)).2⟩)
      rw [slotCost,Nat.succ_mul]; exact Nat.add_le_add (ih (by omega)) step
  have costOK:=law.mono (Nat.mul_le_mul_left 3 size) ((bound _ le_rfl).trans (Nat.mul_le_mul_right B size))
  have safe:=transporters_of_lifts π K A r t (fun i=>idx (A (i+1))) n (fun i _=>stab _) costOK
  obtain ⟨u,zero,last,joined,orbits⟩:=closed_lift π A Z r (fun i=>(s i)⁻¹) n cl (congrArg Inv.inv same)
    transport (by intro i hi; simpa [A,Z] using joins i hi) safe
  refine ⟨fun i=>u i•A i,by simp [zero,A],last,?_⟩
  intro i hi
  obtain ⟨k,hk,p,q⟩:=orbits i hi
  refine ⟨k,hk,?_,?_⟩
  · simpa [A] using p.symm
  · exact (show k•b i=u i•Z i by simpa [Z] using q.symm).trans (joined i hi)

/-- One depth works for all paths of at most M sides. Only finite
edge orbits and the conjugacy descriptions of the vertex stabilizers
are used to turn the variable products into one bounded-cost family. -/
theorem polygon_depth (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (F:Family H)
    (E:SimpleGraph V) (R:Finset V) (edges:∀a b,E.Adj a b→∃g:G,g•a∈R ∧ g•b∈R)
    (model:∀v:V,∃(j:I) (t:G),MulAction.stabilizer G v=(H j).map (MulAut.conj t).toMonoidHom)
    (M:ℕ) : ∃d:ℕ,∀{K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}
      (f:Filling F K bad),FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d → PolygonsLift E f.kernel M := by
  obtain ⟨B,law⟩:=polygon_control m E R edges model M
  obtain ⟨d,deep⟩:=product_depth_of_quasiconvex m C hyp qc F B
  refine ⟨d,?_⟩
  intro K bad f h
  have lifts:=law (QuotientGroup.mk' f.kernel) K (fun s _ cost killed=>deep f h s cost ((QuotientGroup.eq_one_iff _).mp killed))
  simpa only [QuotientGroup.ker_mk'] using lifts

end WellNestedWordProblem.CubicalGeometry.LinkProducts
#print axioms WellNestedWordProblem.CubicalGeometry.LinkProducts.polygon_depth
