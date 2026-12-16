import WNSurfaceGraphRatios
namespace WellNestedWordProblem.SurfaceGraph.Ratio
attribute [local instance] WNPlane.projectInstance
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
variable {G I T:Type} [Group G] [Fintype I] {ev:T→G}

theorem weights (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (l:I→G) (live:∀i,MullerSchupp.ParentCosets.InfiniteOrder (l i)) :
    ∃K:I→ℕ,(∀i,0<K i) ∧ ∀i j p q,0<p→0<q→Match (l i) p (l j) q→K i*q=K j*p := by
  classical
  let cls (i:I) := Quotient.mk (classes l) i
  let root (i:I) := (cls i).out
  have h (i:I) : Common (l (root i)) (l i) := Quotient.exact (Quotient.out_eq (cls i))
  choose a b ap bp agrees using h
  let all := ∏i,a i
  have allpos : 0<all := Finset.prod_pos (fun i _=>ap i)
  have divides (i) : a i∣all := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let K := fun i=>b i*(all/a i)
  have multiplied (i) : a i*K i=b i*all := by
    dsimp [K]
    calc a i*(b i*(all/a i)) = b i*((all/a i)*a i) := by ac_rfl
         _ = _ := by rw [Nat.div_mul_cancel (divides i)]
  refine ⟨K,?_,?_⟩
  · intro i; exact Nat.mul_pos (bp i) (Nat.div_pos (Nat.le_of_dvd allpos (divides i)) (ap i))
  · intro i j p q pp qq bond
    have eq : cls i=cls j := Quotient.sound (show Common _ _ from ⟨p,q,pp,qq,bond⟩)
    have rootEq : root i=root j := congrArg Quotient.out eq
    have reach := chain (agrees i) bond
    rw [rootEq] at reach
    have ratio := unique m wp (live (root j)) reach (agrees j)
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (ap i) (ap j))
    calc (a i*a j)*(K i*q) = (((a i*K i)*a j)*q) := by ac_rfl
         _ = ((a j*(q*b i))*all) := by rw [multiplied]; ac_rfl
         _ = (((a i*p)*b j)*all) := by rw [ratio]
         _ = (a i*a j)*(K j*p) := by
            calc ((a i*p)*b j)*all = (b j*all)*(a i*p) := by ac_rfl
                 _ = _ := by rw [←multiplied]; ac_rfl

/-- Positive circle degrees divisible by every incident attachment
degree, arbitrarily deep, and compatible across each annulus. -/
theorem synchronized {E:Type} [Fintype E] (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (l:I→G) (live:∀i,MullerSchupp.ParentCosets.InfiniteOrder (l i)) (site:E→I) (deg:E→ℕ) (pos:∀e,0<deg e) :
    ∃K:I→ℕ, (∀i,0<K i) ∧ (∀e,deg e∣K (site e) ∧ 3≤K (site e)/deg e) ∧
      ∀e f,Match (l (site e)) (deg e) (l (site f)) (deg f)→K (site e)/deg e=K (site f)/deg f := by
  classical
  obtain ⟨w,wpw,rat⟩ := weights m wp l live
  let L := ∏e,deg e
  have hp : 0<L := Finset.prod_pos (fun e _=>pos e)
  have div (e) : deg e∣L := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  let K := fun i=>3*L*w i
  have dvd (e) (i) : deg e∣K i := (div e).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  refine ⟨K,fun i=>Nat.mul_pos (Nat.mul_pos (by decide) hp) (wpw i),fun e=>⟨dvd e _,?_⟩,?_⟩
  · have el := Nat.le_of_dvd hp (div e)
    apply (Nat.le_div_iff_mul_le (pos e)).mpr
    exact (Nat.mul_le_mul_left 3 el).trans (Nat.le_mul_of_pos_right _ (wpw _))
  · intro e f link
    have eq := rat _ _ _ _ (pos e) (pos f) link
    have scale : K (site e)*deg f=K (site f)*deg e := by simpa only [K,Nat.mul_assoc] using congrArg (fun u=>3*L*u) eq
    have h1 := Nat.div_mul_cancel (dvd e (site e))
    have h2 := Nat.div_mul_cancel (dvd f (site f))
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos e) (pos f))
    calc (deg e*deg f)*(K (site e)/deg e) = ((K (site e)/deg e)*deg e)*deg f := by ac_rfl
         _ = K (site f)*deg e := by rw [h1,scale]
         _ = ((K (site f)/deg f)*deg f)*deg e := congrArg (·*deg e) h2.symm
         _ = _ := by ac_rfl

#print axioms synchronized
end WellNestedWordProblem.SurfaceGraph.Ratio
