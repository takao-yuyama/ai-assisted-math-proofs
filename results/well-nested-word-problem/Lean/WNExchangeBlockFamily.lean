import WNExchangeFactorization
import WNExchangeDegreeStep

/-! Partition the original ordered product into the exact list of roles
required by the cut. On each role the translated donor retains the same
number of genuinely independent factors, with a uniform radius bound. -/
namespace WellNestedWordProblem.Exchange.BlockFamily
open WellNestedWordProblem.Exchange.Factorization WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.DonorModel WellNestedWordProblem.Exchange.RenderedFamily
open WellNestedWordProblem.Exchange.TraverseLaws WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.Mixed
variable {G T Y : Type} [Group G] {e : T→G} {d l r : Nat} {sg : Fin d→Bool} {δ : ℝ}

noncomputable def enumerate (g : Grid d sg) := enumeration (list g) (nodup g) covers

noncomputable def coords (g : Grid d sg) {v : Y→G} (z : Factors e ((list g).length*l) r δ Y v) :
    Y≃(R g→Fin l→z.domain) :=
  (z.coords.trans (chop (list g).length l z.domain)).trans (Equiv.arrowCongr (enumerate g) (.refl _))

noncomputable def block (g : Grid d sg) {v : Y→G} (z : Factors e ((list g).length*l) r δ Y v) (i : R g) :=
  WellNestedWordProblem.Exchange.UniformProducts.product (fun j => z.factor (index ((enumerate g).symm i) j))

noncomputable def factored (g : Grid d sg) {v : Y→G} (z : Factors e ((list g).length*l) r δ Y v) (i : R g) :
    Factors e l r δ (Fin l→z.domain) (block g z i) :=
  direct _ (fun _ => z.bounded _) (fun _ => z.atoms _)

theorem joined (g : Grid d sg) {v : Y→G} (z : Factors e ((list g).length*l) r δ Y v) (y : Y) :
    v y=((list g).map (fun i => block g z i (coords g z y i))).prod := by
  rw [z.reads,regroup]
  let E := enumerate g
  let w (i : R g) := block g z i (coords g z y i)
  change _=((list g).map w).prod
  have enum : List.ofFn (fun i => E i)=list g := List.ofFn_getElem
  have map_eq := congrArg (List.map w) enum
  rw [←map_eq,List.map_ofFn]
  unfold WellNestedWordProblem.Exchange.UniformProducts.product
  congr 1
  apply congrArg List.ofFn
  funext i
  change _=block g z (E i) (coords g z y (E i))
  unfold block coords
  simp [E,Equiv.arrowCongr,WellNestedWordProblem.Exchange.UniformProducts.product]

theorem donor (g : Grid d sg) (pos : 0<l) {B : Type} (f : R g→B→G) (bs : R g→B) (Z : R g→B→G)
    (fact : ∀i,Factors e l r δ B (f i)) (w : Nat) (wr : r≤w) (rad : ∀i y,Radius e w (f i y))
    (trans : ∀i,∃pre : List (R g),pre.Sublist (list g) ∧ ∀x,Z i x=conjugate
      (1*(pre.map (fun t => f t (bs t))).prod) (f i x*(f i (bs i))⁻¹)) (i : R g) :
    Nonempty (Factors e l ((2*(list g).length+2)*w) δ B (Z i)) := by
  obtain ⟨pre,sub,eq⟩ := trans i
  let left := (pre.map (fun j => f j (bs j))).prod
  let right := (f i (bs i))⁻¹*left⁻¹
  let t := (list g).length
  have L : Radius e (t*w) left := by
    have h := WellNestedWordProblem.Exchange.Radius.product pre (fun j => f j (bs j)) (fun _ => w) (fun j _ => rad j _)
    simp only [List.map_const',List.sum_replicate_nat] at h
    exact h.mono (Nat.mul_le_mul_right w sub.length_le)
  have Rb : Radius e (w+t*w) right := (rad i (bs i)).inv.mul L.inv
  have same : Z i=fun y => left*f i y*right := by
    funext y; rw [eq]; simp [left,right,conjugate,mul_assoc]
  rw [same]
  refine ⟨weaken (translated (fact i) pos left right L Rb) ?_ le_rfl⟩
  change t*w+r+(w+t*w)≤(2*t+2)*w
  nlinarith

#print axioms joined
#print axioms donor
end WellNestedWordProblem.Exchange.BlockFamily
