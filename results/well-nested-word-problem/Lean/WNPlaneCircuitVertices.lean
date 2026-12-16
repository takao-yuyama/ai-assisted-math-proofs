import WNPlaneRowProducts
import WNPlaneTrackedFactors

/-! Reference circuit vertices and their evaluations at the actual red
tuple. The cyclic order starts after red component zero. -/
namespace WNPlane.EvaluationProduct
open RowProducts VirtualCentralizer WellNestedWordProblem.EndpointFreeProduct
attribute [local instance] WNPlane.projectInstance
variable {F G I X:Type} [Group F] [Group G] {r:ℕ}

def gaps (c u:Fin r→G) (i:Fin r) := c i*u (finRotate r i)
def rowsOf (c:Fin r→G) (u:X→Fin r→G) (i:Fin r) (y:X) := partialProduct (gaps c (u y)) i.val

noncomputable def syllable (A:Axes.System G) (f:I→F→*G) (W:Fin r→Formal A f) (b:Fin r→G) (i:Fin r) :=
  translate A f (partialProduct b i.val) (W i)

theorem prefix_eval (A:Axes.System G) (f:I→F→*G) (W:Fin r→Formal A f) (b:Fin r→G)
    (h:F) (n:ℕ) (hn:n≤r) : Ev A f h (partialProduct (syllable A f W b) n)*partialProduct b n=
      partialProduct (fun i => Ev A f h (W i)*b i) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let i:Fin r := ⟨n,by omega⟩
    change Ev A f h (partialProduct _ (i.val+1))*partialProduct _ (i.val+1)=partialProduct _ (i.val+1)
    rw [succ,succ,succ,map_mul]
    change Ev A f h (partialProduct _ n)*Ev A f h (translate A f (partialProduct b n) (W i))*(partialProduct b n*b i)=_
    rw [translate_eval,show Ev A f h (partialProduct (syllable A f W b) n)*(partialProduct b n*Ev A f h (W i)*(partialProduct b n)⁻¹)*(partialProduct b n*b i)=
      (Ev A f h (partialProduct (syllable A f W b) n)*partialProduct b n)*(Ev A f h (W i)*b i) by group,ih (by omega)]

theorem loop_of_circle (A:Axes.System G) (f:I→F→*G) (inj:Function.Injective (allEv A f))
    (W:Fin r→Formal A f) (c u:Fin r→G)
    (closed:∀h:F,(List.ofFn (fun i => u i*(Ev A f h (W i)*c i))).prod=1) :
    (List.ofFn (syllable A f W (gaps c u))).prod=1 := by
  have rotated (h:F) : (List.ofFn (fun i => Ev A f h (W i)*gaps c u i)).prod=1 := by
    simpa only [gaps,mul_assoc] using rotate_identity u (fun i => Ev A f h (W i)*c i) (closed h)
  have baseline : (List.ofFn (gaps c u)).prod=1 := by
    simpa only [identity_eval,one_mul] using rotated (1:F)
  apply inj
  funext h
  change Ev A f h _=Ev A f h 1
  rw [map_one]
  have e := prefix_eval A f W (gaps c u) h r le_rfl
  simpa only [full,baseline,mul_one,rotated] using e

theorem vertices (A:Axes.System G) (f:I→F→*G) (inj:Function.Injective (allEv A f))
    (w:Fin r→List (Letter F (Moving f) A.Dir)) (c:Fin r→G) (u:X→Fin r→G) (Q:Set X) (x y:X)
    (tr:Tracked A f (rowsOf c u) Q w x) (hy:y∈Q)
    (closed:∀h:F,(List.ofFn (fun i => u x i*(Ev A f h (spelling (w i))*c i))).prod=1) :
    ∃s t:Fin r→Formal A f,∃φ:Formal A f→*Formal A f,
      (∀i,s i*spelling (shifted A f (rowsOf c u) w x i)=t i) ∧ (∀i,t i=s (finRotate r i)) ∧
      ∀h:F,∀anchor:G,∀i:Fin r,
        let actual := partialProduct (fun j => Ev A f h (spelling (w j))*gaps c (u y) j) i.val
        (anchor*actual=(anchor*Ev A f h (φ (s i)))*rowsOf c u i y) ∧
        ((anchor*actual)*(Ev A f h (spelling (w i))*c i)=(anchor*Ev A f h (φ (t i)))*(rowsOf c u i y*c i)) := by
  let W (i:Fin r):Formal A f := spelling (w i)
  let lab (z:X) := syllable A f W (gaps c (u z))
  let s (i:Fin r) := partialProduct (lab x) i.val
  let t (i:Fin r) := s i*lab x i
  have loop := loop_of_circle A f inj W c (u x) closed
  obtain ⟨φ,all⟩ := transport_words A f inj (rowsOf c u) Q w x y tr hy
  have moved (i:Fin r) : φ (lab x i)=lab y i := all i (w i) (.refl _)
  have starts (i:Fin r) : φ (s i)=partialProduct (lab y) i.val := by
    change φ (partialProduct (lab x) i.val)=_
    rw [map_prefix]; simp_rw [moved]
  have path (i:Fin r) : s i*spelling (shifted A f (rowsOf c u) w x i)=t i := by
    rw [shifted,shifted_spelling]; rfl
  refine ⟨s,t,φ,path,fun i => next_prefix (lab x) loop i,?_⟩
  intro h anchor i
  let b := gaps c (u y)
  let g := partialProduct b i.val
  have base := prefix_eval A f W b h i.val i.isLt.le
  change Ev A f h (partialProduct (lab y) i.val)*g=partialProduct (fun j => Ev A f h (W j)*b j) i.val at base
  change anchor*partialProduct (fun j => Ev A f h (W j)*b j) i.val=anchor*Ev A f h (φ (s i))*g ∧
    anchor*partialProduct (fun j => Ev A f h (W j)*b j) i.val*(Ev A f h (W i)*c i)=
      anchor*Ev A f h (φ (t i))*(g*c i)
  have finish : t i=s i*lab x i := rfl
  rw [←base,starts,finish,map_mul,moved,map_mul,starts]
  change _ ∧ _=anchor*(Ev A f h (partialProduct (lab y) i.val)*Ev A f h (translate A f g (W i)))*(g*c i)
  rw [translate_eval]
  constructor <;> group

#print axioms vertices
end WNPlane.EvaluationProduct
