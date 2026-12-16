import WNGeometryOrdinaryDehn
import Mathlib.Tactic.Linarith

/-! A discrete line integral on the Cayley graph.  This initial estimate
does not require a disk diagram.  It bounds the integral on the boundary of a
fixed relator and is uniform over translates of that relator. -/
namespace WellNestedWordProblem.Geometry.OrdinaryIntegral
open WellNestedWordProblem.Geometry.Electric.Combing (ordinaryWord SignedConjugate)
variable {G T : Type} [Group G]

@[ext] structure Transport (G : Type) where
  dest : G
  shift : G → Int

instance instGroupTransport : Group (Transport G) where
  one := ⟨1,fun _=>0⟩
  mul u v := ⟨u.dest*v.dest,fun x => u.shift x + v.shift (x*u.dest)⟩
  inv u := ⟨u.dest⁻¹,fun x => -(u.shift (x*u.dest⁻¹))⟩
  mul_assoc u v w := by
    apply Transport.ext
    · exact mul_assoc .. 
    · funext x
      change (u.shift x + v.shift (x*u.dest)) + w.shift (x*(u.dest*v.dest)) = u.shift x + (v.shift (x*u.dest) + w.shift ((x*u.dest)*v.dest))
      simp [mul_assoc,add_assoc]
  one_mul u := by
    apply Transport.ext
    · exact one_mul _
    · funext x; change 0+u.shift (x*1)=_; simp
  mul_one u := by
    apply Transport.ext
    · exact mul_one _
    · funext x; exact add_zero _
  inv_mul_cancel u := by
    apply Transport.ext
    · exact inv_mul_cancel _
    · funext x; change -(u.shift (x*u.dest⁻¹)) + u.shift (x*u.dest⁻¹)=0; omega

def cochain (f g : G→Int) (x y:G) : Int := (g x + g y)*(f y - f x)

omit [Group G] in
private theorem cochain_swap (f g : G→Int) (x y : G) : cochain f g y x = -cochain f g x y := by
  unfold cochain; ring

def transport (ev : T→G) (f g : G→Int) : FreeGroup T →* Transport G :=
  FreeGroup.lift (fun t => ⟨ev t, fun x => cochain f g x (x*ev t)⟩)

def integral (ev : T→G) (f g : G→Int) (w : FreeGroup T) (x : G) :=
  (transport ev f g w).shift x

private def destHom : Transport G →* G where
  toFun := Transport.dest
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem transport_dest (ev : T→G) (f g : G→Int) (w : FreeGroup T) :
    (transport ev f g w).dest=FreeGroup.lift ev w := by
  have eq : destHom.comp (transport ev f g)=FreeGroup.lift ev := by
    apply FreeGroup.ext_hom
    intro t
    simp [transport,destHom]
  exact DFunLike.congr_fun eq w

@[simp] theorem integral_one (ev : T→G) (f g : G→Int) (x : G) :
    integral ev f g 1 x=0 := by simp [integral]; rfl

theorem integral_mul (ev : T→G) (f g : G→Int) (a b : FreeGroup T) (x : G) :
    integral ev f g (a*b) x=integral ev f g a x + integral ev f g b (x*FreeGroup.lift ev a) := by
  simp only [integral,map_mul]
  change _ + (transport ev f g b).shift (x*(transport ev f g a).dest)=_
  rw [transport_dest]

theorem integral_inv (ev : T→G) (f g : G→Int) (a : FreeGroup T) (x : G) :
    integral ev f g a⁻¹ x = -integral ev f g a (x*(FreeGroup.lift ev a)⁻¹) := by
  simp only [integral,map_inv]
  change -((transport ev f g a).shift (x*(transport ev f g a).dest⁻¹))=_
  rw [transport_dest]

theorem integral_conj (ev : T→G) (f g : G→Int) (a r : FreeGroup T)
    (null : FreeGroup.lift ev r=1) (x : G) :
    integral ev f g (a*r*a⁻¹) x=integral ev f g r (x*FreeGroup.lift ev a) := by
  simp [integral_mul,integral_inv,null,mul_assoc]

def signed (ev : T→G) (t : T × Bool) : G := if t.2 then ev t.1 else (ev t.1)⁻¹

private theorem cons_word (t : T × Bool) (w : List (T × Bool)) :
    ordinaryWord (t::w)=signed FreeGroup.of t*ordinaryWord w := by
  simp [ordinaryWord,signed]

@[simp] theorem eval_signed (ev : T→G) (t : T × Bool) :
    FreeGroup.lift ev (signed FreeGroup.of t)=signed ev t := by
  rcases t with ⟨t,b⟩; cases b <;> simp [signed]

theorem integral_signed (ev : T→G) (f g : G→Int) (t : T × Bool) (x : G) :
    integral ev f g (signed FreeGroup.of t) x = cochain f g x (x*signed ev t) := by
  rcases t with ⟨t,b⟩
  cases b
  · simp only [signed,Bool.false_eq_true,ite_false,integral_inv,FreeGroup.lift_apply_of]
    simp [integral,transport,mul_assoc,cochain_swap f g x]
  · simp [integral,transport,signed]

def EdgeLipschitz (ev : T→G) (f : G→Int) := ∀ x t, |f (x*signed ev t)-f x|≤1

private theorem word_change (ev : T→G) (f : G→Int) (hf : EdgeLipschitz ev f)
    (x : G) (w : List (T × Bool)) : |f (x*FreeGroup.lift ev (ordinaryWord w))-f x| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [ordinaryWord]
  | cons t w ih =>
    rw [cons_word,map_mul,eval_signed,←mul_assoc]
    have a := ih (x*signed ev t)
    have b := hf x t
    simp only [List.length_cons,Nat.cast_succ]
    exact (abs_sub_le ..).trans (add_le_add a b)

private theorem grow_error (a b c n : Int) (ha : |a|≤n^2) (hb : |b|≤1) (hc : |c|≤2*n) :
    |(a+b)+c|≤(n+1)^2 := by
  have p := abs_add_le a b
  have q := abs_add_le (a+b) c
  nlinarith

/-- Midpoint symmetrisation of g df is antisymmetric.  Subtracting the
constant g(x) gives a quadratic estimate for the integral on a subpath. -/
theorem centered (ev : T→G) (f g : G→Int) (hf : EdgeLipschitz ev f) (hg : EdgeLipschitz ev g)
    (x : G) (w : List (T × Bool)) :
    |integral ev f g (ordinaryWord w) x - 2*g x*(f (x*FreeGroup.lift ev (ordinaryWord w))-f x)|
      ≤ (w.length:Int)^2 := by
  induction w generalizing x with
  | nil => simp [ordinaryWord]
  | cons t w ih =>
    let y := x*signed ev t
    let z := y*FreeGroup.lift ev (ordinaryWord w)
    let dG := g y-g x
    let dF := f y-f x
    let trail := f z-f y
    have ag : |dG|≤1 := hg x t
    have af : |dF|≤1 := hf x t
    have atail : |trail|≤w.length := word_change ev f hf y w
    have e1 : |dG*dF|≤1 := by
      rw [abs_mul]; nlinarith [abs_nonneg dG,abs_nonneg dF,
        mul_nonneg (sub_nonneg.mpr ag) (show 0≤|dF| from abs_nonneg _)]
    have e2 : |2*dG*trail|≤2*w.length := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by decide : (0:Int)≤2)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ag (by decide)) (abs_nonneg trail)).trans
        (by simpa using mul_le_mul_of_nonneg_left atail (by decide : (0:Int)≤2))
    have changeOfOrigin : integral ev f g (ordinaryWord (t::w)) x -
          2*g x*(f (x*FreeGroup.lift ev (ordinaryWord (t::w)))-f x)
        = (integral ev f g (ordinaryWord w) y - 2*g y*trail) + dG*dF + 2*dG*trail := by
      rw [cons_word,integral_mul,integral_signed,map_mul,eval_signed,←mul_assoc]
      dsimp [dF,dG,trail,z,y,cochain]
      ring
    rw [changeOfOrigin]
    have h := ih y
    change |integral ev f g (ordinaryWord w) y-2*g y*trail|≤_ at h
    simp only [List.length_cons,Nat.cast_succ]
    exact grow_error _ _ _ _ h e1 e2

theorem spelling_exists (v : FreeGroup T) :
    ∃ w : List (T × Bool), ordinaryWord w=v := by
  induction v using Quot.inductionOn with
  | h w =>
    refine ⟨w,?_⟩
    change ordinaryWord w=FreeGroup.mk w
    rw [←FreeGroup.lift_of_apply (FreeGroup.mk w),FreeGroup.lift_mk]
    unfold ordinaryWord
    congr 1
    apply List.map_congr_left
    intro t _
    obtain ⟨t,b⟩ := t
    cases b <;> rfl

private theorem relator_bound (ev : T→G) (rels : List (FreeGroup T))
    (valid : ∀r∈rels,FreeGroup.lift ev r=1) :
    ∃ D : Int, 0≤D ∧ ∀r∈rels,∀f g,EdgeLipschitz ev f→EdgeLipschitz ev g→
      ∀ x, |integral ev f g r x|≤D := by
  induction rels with
  | nil => exact ⟨0,le_refl _,by simp⟩
  | cons r rs ih =>
    have null := valid r (by simp)
    obtain ⟨w,rfl⟩ := spelling_exists r
    obtain ⟨D,non,all⟩ := ih (fun s hs => valid s (by simp [hs]))
    refine ⟨max D ((w.length:Int)^2),non.trans (le_max_left ..),?_⟩
    intro s hs f g hf hg x
    rcases List.mem_cons.mp hs with rfl|hr
    · have e := centered ev f g hf hg x w
      rw [null] at e
      exact (by simpa using e : |integral ev f g (ordinaryWord w) x|≤(w.length:Int)^2).trans (le_max_right ..)
    · exact (all s hr f g hf hg x).trans (le_max_left ..)

/-- A linear ordinary Dehn bound gives a single constant controlling
the integral of g df around *every* null word for every pair of
integer-valued edge-Lipschitz functions, uniformly at every basepoint. -/
theorem linear_integral (ev : T→G) (rels : List (FreeGroup T)) (L : Nat)
    (valid : ∀r∈rels,FreeGroup.lift ev r=1)
    (fill : ∀ w : List (T × Bool),FreeGroup.lift ev (ordinaryWord w)=1 →
      ∃ vs : List (FreeGroup T), vs.length≤L*w.length ∧
        (∀ v∈vs,SignedConjugate rels v) ∧ ordinaryWord w=vs.prod) :
    ∃ K : Int, 0≤K ∧ ∀ f g, EdgeLipschitz ev f→EdgeLipschitz ev g→
      ∀ w x, FreeGroup.lift ev (ordinaryWord w)=1 → |integral ev f g (ordinaryWord w) x|≤K*w.length := by
  obtain ⟨D,non,all⟩ := relator_bound ev rels valid
  refine ⟨L*D, mul_nonneg (by positivity) non,?_⟩
  intro f g hf hg w x h
  obtain ⟨vs,len,conjugates,prod⟩ := fill w h
  have factor (s) (hs : SignedConjugate rels s) (x:G) : |integral ev f g s x|≤D := by
    obtain ⟨r,hr,y,rfl|rfl⟩ := hs
    · rw [integral_conj _ _ _ _ _ (valid r hr)]
      exact all r hr f g hf hg _
    · rw [integral_conj _ _ _ _ _ (by simp [valid r hr]),integral_inv,abs_neg]
      exact all r hr f g hf hg _
  have product (us : List (FreeGroup T)) (hs : ∀u∈us,SignedConjugate rels u) (z:G) :
      |integral ev f g us.prod z|≤(us.length:Int)*D := by
    induction us generalizing z with
    | nil => simp
    | cons u us ih =>
      rw [List.prod_cons,integral_mul]
      have b := ih (fun v hv => hs v (by simp [hv])) (z*FreeGroup.lift ev u)
      have a := factor u (hs u (by simp)) z
      exact (abs_add_le ..).trans (by simpa [add_mul,add_comm] using add_le_add a b)
  rw [prod]
  have len' : (vs.length:Int) ≤ L*(w.length:Int) := by exact_mod_cast len
  calc _ ≤ vs.length*D := product vs conjugates x
       _ ≤ (L*w.length)*D := mul_le_mul_of_nonneg_right len' non
       _ = (L*D)*w.length := by ring

#print axioms centered
#print axioms linear_integral
end WellNestedWordProblem.Geometry.OrdinaryIntegral
