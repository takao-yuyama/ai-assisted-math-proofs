import WNPlaneChartProgression
import WNGeometryItineraries
import WNRelativeGrowth

/-! Polynomial relative ball growth forces a one-variable power product
living in the subgroup to be a translate of a homomorphism on an infinite
arithmetic progression. -/
namespace WNPlane.Transversal
open WellNestedWordProblem.Geometry.Itineraries
open WellNestedMCFG PolynomialGrowth
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {r : ℕ} {G T : Type} [Group G]

def product (P : ℕ→G) (x : Vec r) : G := ((List.finRange r).map fun i => P (x i)).prod

private theorem cancel_points (P : ℕ→G) (i : Fin r) (t h : ℕ) (four : FourPoints (product P) i t h) :
    ∃ c:G, ∀s:ℕ, P (t+s*h)=c^s*P t := by
  obtain ⟨l,r',lr⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have all := List.pairwise_lt_finRange r
  rw [lr,List.pairwise_append] at all
  have ll (j : Fin r) (hj : j∈l) : j < i := all.2.2 j hj i (by simp)
  have rr (j : Fin r) (hj : j∈r') : i < j := (List.pairwise_cons.mp all.2.1).1 j hj
  let eval (x : Vec r) (u : List (Fin r)) := (u.map fun j => P (x j)).prod
  have split (x : Vec r) : product P x=eval x l*(P (x i)*eval x r') := by simp [product,lr,eval]
  have agree {x y : Vec r} {ls : List (Fin r)} (e : ∀j∈ls,x j=y j) : eval x ls=eval y ls := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj; rw [e j hj]
  let Q (s:ℕ) := P (t+s*h)
  have ratios (s : ℕ) : (Q s)⁻¹*Q (s+1)=(Q (s+1))⁻¹*Q (s+2) := by
    obtain ⟨x,y,eq,shift,first,xi,yi⟩ := four s
    have at_same (z : Vec r) (j : Fin r) (e : i≠j) : (z+h • axis i) j=z j := by simp [axis,e]
    have at_i (z : Vec r) : (z+h • axis i) i=z i+h := by simp [axis]
    have unchanged (z : Vec r) (ls : List (Fin r)) (different : ∀j∈ls,i≠j) :
        eval (z+h • axis i) ls=eval z ls := agree fun j hj => at_same z j (different _ hj)
    have same := agree (fun j hj => first j (ll j hj))
    rw [split,split,same] at eq
    rw [split,split,unchanged x l (fun j hj => (ll j hj).ne'),unchanged y l (fun j hj => (ll j hj).ne'),
      same,unchanged x r' (fun j hj => (rr j hj).ne),unchanged y r' (fun j hj => (rr j hj).ne),at_i,at_i] at shift
    have eq₁ := mul_left_cancel eq
    have eq₂ := mul_left_cancel shift
    have ratio (a b U V : G) (e : a*U=b*V) : a⁻¹*b=U*V⁻¹ := by
      simpa [mul_assoc] using (congrArg (fun z => a⁻¹*z*V⁻¹) e).symm
    have ee := (ratio _ _ _ _ eq₁).trans (ratio _ _ _ _ eq₂).symm
    rw [yi,xi] at ee
    simpa only [Q,Nat.add_mul,Nat.one_mul,Nat.two_mul,Nat.add_assoc] using ee
  let delta := (Q 0)⁻¹*Q 1
  have const_ (s : ℕ) : (Q s)⁻¹*Q (s+1)=delta := by
    induction s with | zero => rfl | succ s ih => exact (ratios s).symm.trans ih
  have qpow (s : ℕ) : Q s=Q 0*delta^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have eq := congrArg (Q s * ·) (const_ s)
      rw [←mul_assoc,mul_inv_cancel,one_mul] at eq
      rw [eq,ih,pow_succ,mul_assoc]
  refine ⟨MulAut.conj (Q 0) delta,fun s => ?_⟩
  have e := qpow s
  have start : P t=Q 0 := by simp [Q]
  rw [start,←map_pow (MulAut.conj (Q 0)) delta s,MulAut.conj_apply]
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using e

def polynomial (l : List (Atom G Unit)) (t : ℕ) := read (val (fun _ => t)) l

private def tupleWord (l : List (Atom G Unit)) (f : Fin r→C) : List (Atom G C) :=
  (List.finRange r).flatMap fun i => l.map (liftAtom (fun _ => f i))

private theorem word_value (l : List (Atom G Unit)) (f : Fin r→C) (v : C→ℕ) :
    read (val v) (tupleWord l f)=product (polynomial l) (v∘f) := by
  have aux (is : List (Fin r)) : read (val v) (is.flatMap fun i => l.map (liftAtom (fun _ => f i))) =
      (is.map fun i => polynomial l (v (f i))).prod := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons,MullerSchupp.GrammarDifferences.read_append,lift_val,List.map_cons,List.prod_cons]
      exact congrArg (polynomial l (v (f i)) * ·) ih
  exact aux (List.finRange r)

theorem product_eq_semilinear {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (l : List (Atom G Unit)) (r : ℕ) :
    IsSemilinearSet {p : Vec r × Vec r | product (polynomial l) p.1=product (polynomial l) p.2} := by
  let both : Vec r × Vec r →+ (Fin r⊕Fin r→ℕ) :=
    ⟨⟨fun x => Sum.elim x.1 x.2,by funext j; cases j <;> rfl⟩,by intros; funext j; cases j <;> rfl⟩
  have eq := (equality m wp (tupleWord l (Sum.inl : Fin r→Fin r⊕Fin r))
    (tupleWord l (Sum.inr : Fin r→Fin r⊕Fin r))).preimage both
  convert eq using 1
  ext x
  change _ ↔ read (val (both x)) _=read (val (both x)) _
  rw [word_value,word_value]
  rfl

private theorem polynomial_radius (l : List (Atom G Unit)) {S : Set G} (gen : Subgroup.closure S=⊤) :
    ∃k,∀t,polynomial l t∈cayleyBall S (k*(t+1)) := by
  induction l with
  | nil => exact ⟨0,fun _ => one_mem_cayleyBall _ _⟩
  | cons a l ih =>
    obtain ⟨K,hK⟩ := ih
    have per : ∃k, ∀t:ℕ,val (fun _ : Unit => t) a∈cayleyBall S (k*(t+1)) := by
      cases a with
      | constant g =>
        obtain ⟨k,hk⟩ := exists_mem_cayleyBall_of_closure_eq_top gen g
        exact ⟨k,fun t => cayleyBall_monotone S (by rw [Nat.mul_add,Nat.mul_one]; omega) hk⟩
      | power g j =>
        obtain ⟨k,hk⟩ := exists_mem_cayleyBall_of_closure_eq_top gen g
        have pw (t : ℕ) : MullerSchupp.ParentCosets.pow g t∈cayleyBall S (k*t) := by
          induction t with
          | zero => exact one_mem_cayleyBall _ _
          | succ t ih => rw [Nat.mul_succ]; exact mul_mem_cayleyBall _ ih hk
        exact ⟨k,fun t => cayleyBall_monotone S (by rw [Nat.mul_add,Nat.mul_one]; omega) (pw t)⟩
    obtain ⟨k,hk⟩ := per
    refine ⟨k+K,fun t => ?_⟩
    rw [Nat.add_mul]
    exact mul_mem_cayleyBall S (hk t) (hK t)

private theorem image_growth (l : List (Atom G Unit)) {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤)
    (H : Subgroup G) (inside : ∀t,polynomial l t∈H) {C d : ℕ}
    (growth : ∀R:ℕ,(cayleyBall S R∩(H:Set G)).ncard≤C*(R+1)^d) (r : ℕ) :
    PolynomialImage (r:=r) (product (polynomial l)) d := by
  classical
  obtain ⟨k,hk⟩ := polynomial_radius l gen
  let R := r*k
  refine ⟨C*(R+1)^d,fun B => ?_⟩
  have ball {x : Vec r} (hx : x∈box r B) :
      product (polynomial l) x∈cayleyBall S (R*(B+1)) := by
    have hs (is : List (Fin r)) : (is.map (fun i => polynomial l (x i))).prod∈cayleyBall S (is.length*(k*(B+1))) := by
      induction is with
      | nil => exact one_mem_cayleyBall _ _
      | cons i is ih =>
        rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact mul_mem_cayleyBall S (cayleyBall_monotone S (Nat.mul_le_mul_left _ (Nat.add_le_add_right ((mem_box _ _).mp hx i) _)) (hk _)) ih
    simpa [product,R,Nat.mul_assoc] using hs (List.finRange r)
  have subset : ((imageBox (r:=r) (product (polynomial l)) B : Finset G) : Set G)⊆(cayleyBall S (R*(B+1))∩(H:Set G)) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨ball hx,H.list_prod_mem (fun g hg => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg; exact inside _)⟩
  have card := Set.ncard_le_ncard subset ((finite_cayleyBall fin _).inter_of_left _)
  rw [Set.ncard_coe_finset] at card
  have scale : R*(B+1)+1 ≤ (R+1)*(B+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
  have upper := Nat.mul_le_mul_left C (Nat.pow_le_pow_left scale d)
  exact (card.trans ((growth _).trans upper)).trans_eq (by rw [Nat.mul_pow,Nat.mul_assoc])

theorem power_progression {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (l : List (Atom G Unit)) {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤)
    (H : Subgroup G) (growth : RelativePolynomial S H) (inside : ∀t,polynomial l t∈H) :
    ∃t h : ℕ, 0<h ∧ ∃ c∈H, ∀s:ℕ,polynomial l (t+s*h)=c^s*polynomial l t := by
  obtain ⟨C,d,bd⟩ := growth
  obtain ⟨i,t,h,pos,pts⟩ := progressions _ (product_eq_semilinear m wp l (d+1)) (image_growth l fin gen H inside bd _) (Nat.lt_succ_self _)
  obtain ⟨c,ray⟩ := cancel_points (polynomial l) i t h pts
  have first := ray 1
  simp only [Nat.one_mul,pow_one] at first
  have cmem : c∈H := by
    rw [show c=polynomial l (t+h)*(polynomial l t)⁻¹ by rw [first,mul_inv_cancel_right]]
    exact H.mul_mem (inside _) (H.inv_mem (inside _))
  exact ⟨t,h,pos,c,cmem,ray⟩

private def reparam (t h : ℕ) : Atom G Unit→List (Atom G Unit)
  | .constant g => [.constant g]
  | .power g _ => [.constant (MullerSchupp.ParentCosets.pow g t),.power (MullerSchupp.ParentCosets.pow g h) ()]

private theorem reparam_eval (l : List (Atom G Unit)) (t h s : ℕ) :
    polynomial (l.flatMap (reparam t h)) s=polynomial l (t+s*h) := by
  have single (a : Atom G Unit) :
      read (val (fun _ => s)) (reparam t h a)=val (fun _ => t+s*h) a := by
    cases a with
    | constant g => exact mul_one _
    | power g j =>
      change MullerSchupp.ParentCosets.pow g t*(MullerSchupp.ParentCosets.pow (MullerSchupp.ParentCosets.pow g h) s*1)=MullerSchupp.ParentCosets.pow g (t+s*h)
      rw [mul_one,MullerSchupp.ParentCosets.pow_mul,Nat.mul_comm h s]
      exact (MullerSchupp.ParentCosets.pow_add g _ _).symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    change read _ ((reparam t h a)++l.flatMap _) = _*_
    rw [MullerSchupp.GrammarDifferences.read_append,single]
    exact congrArg (_ * ·) ih

/-- The whole argument works inside a prescribed arithmetic progression,
including when only that progression lands in the subgroup. -/
theorem power_subprogression {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (l : List (Atom G Unit)) {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤)
    (H : Subgroup G) (growth : RelativePolynomial S H) (t₀ h₀ : ℕ)
    (inside : ∀s,polynomial l (t₀+s*h₀)∈H) :
    ∃t h : ℕ, 0<h ∧ ∃ c∈H, ∀s:ℕ,
      polynomial l (t₀+(t+s*h)*h₀)=c^s*polynomial l (t₀+t*h₀) := by
  have inside' (s : ℕ) : polynomial (l.flatMap (reparam t₀ h₀)) s∈H :=
    (reparam_eval l t₀ h₀ s).symm ▸ inside s
  obtain ⟨t,h,pos,c,hc,ray⟩ := power_progression m wp _ fin gen H growth inside'
  exact ⟨t,h,pos,c,hc,by simpa only [reparam_eval] using ray⟩

#print axioms power_subprogression
end WNPlane.Transversal

