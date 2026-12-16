import WellNestedWordProblem.MalnormalSpecialQuotients.RefinedLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinResidual

/-! Finite voltages on hyperplanes lift the original labelled local map.
Each commuting square closes because its opposite edges cross the
same hyperplane. This detects the kernel of the label map on paths. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical Function
variable {L V Q:Type} [Group Q] {E:L→L→Prop} (X:Local E V)
    (τ:Artin (adj X)→*Q)

def weight (s:Bool) (h:Hyperplane X) : Q := if s then τ (gen _ h) else (τ (gen _ h))⁻¹

theorem color_crossed (s:Bool) (a:L) {u v:V} (e:step X s a u v) :
    color X (crossed X s a u v e)=a := by cases s <;> rfl

theorem weights_commute {h k:Hyperplane X} (e:adj X h k) (s t:Bool) :
    Commute (weight X τ s h) (weight X τ t k) := by
  have c:Commute (τ (gen _ h)) (τ (gen _ k)):=(gen_commute e).map τ
  cases s <;> cases t
  · exact c.inv_left.inv_right
  · exact c.inv_left
  · exact c.inv_right
  · exact c

def voltageStep (s:Bool) (a:L) (p q:V×Q) : Prop :=
  ∃e:step X s a p.1 q.1,q.2=p.2*weight X τ s (crossed X s a p.1 q.1 e)

theorem voltage_inverse (a:L) : voltageStep X τ false a=swap (voltageStep X τ true a) := by
  funext p q
  apply propext
  constructor <;> rintro ⟨e,h⟩
  · exact ⟨e,((eq_mul_inv_iff_mul_eq).mp h).symm⟩
  · exact ⟨e,(eq_mul_inv_iff_mul_eq).mpr h.symm⟩

theorem voltage_corners (s t:Bool) (a b:L) (h:E a b) :
    Corners (voltageStep X τ s a) (voltageStep X τ t b) := by
  rintro x y z ⟨xy,hy⟩ ⟨xz,hz⟩
  obtain ⟨w,yw,zw⟩:=signed_corners X s t a b h xy xz
  let u:=crossed X s a x.1 y.1 xy
  let v:=crossed X t b x.1 z.1 xz
  have c:adj X u v:=by simpa [adj,u,v,color_crossed] using h
  refine ⟨(w,y.2*weight X τ t (crossed X t b y.1 w yw)),⟨yw,rfl⟩,⟨zw,?_⟩⟩
  change y.2*weight X τ t (crossed X t b y.1 w yw)=z.2*weight X τ s (crossed X s a z.1 w zw)
  rw [hy,hz,←parallel X s t a b (.inl h) xy xz yw zw,←parallel X t s b a (.inr h) xz xy zw yw,
    mul_assoc,mul_assoc,(weights_commute X τ c s t).eq]

def voltageCover : Local E (V×Q) where
  edge := voltageStep X τ true
  injective_edges a:=by
    constructor
    · rintro x y z ⟨e,h⟩ ⟨f,k⟩
      have first:y.1=z.1:=(X.injective_edges a).next e f
      apply Prod.ext first
      rcases y with ⟨y,t⟩; rcases z with ⟨z,u⟩
      dsimp only at first; subst z
      exact h.trans k.symm
    · rintro x y z ⟨e,h⟩ ⟨f,k⟩
      have first:y.1=z.1:=(X.injective_edges a).prev e f
      apply Prod.ext first
      rcases y with ⟨y,t⟩; rcases z with ⟨z,u⟩
      dsimp only at first; subst z
      exact mul_right_cancel (h.symm.trans k)
  corners a b e:=by
    refine ⟨voltage_corners X τ true true a b e,?_,?_,?_⟩
    · rw [←voltage_inverse]; exact voltage_corners X τ false true a b e
    · rw [←voltage_inverse]; exact voltage_corners X τ true false a b e
    · rw [←voltage_inverse,←voltage_inverse]; exact voltage_corners X τ false false a b e

theorem voltage_path {g:Artin (adj X)} {x y:V} (p:Path (refined X) x g y) :
    Path (voltageCover X τ) (x,1) (labelHom X g) (y,τ g) := by
  induction p with
  | nil => simpa using (Path.nil (_,1))
  | plus a _ e ih =>
    obtain ⟨f,h⟩:=e
    rw [map_mul,labelHom_gen,map_mul]
    exact ih.plus (color X a) ⟨f,by change _= _ * weight _ _ true _; rw [h]; rfl⟩
  | minus a _ e ih =>
    obtain ⟨f,h⟩:=e
    rw [map_mul,map_inv,labelHom_gen,map_mul,map_inv]
    exact ih.minus (color X a) ⟨f,by change _=_*weight _ _ true _; rw [h]; simp [weight]⟩

theorem refined_kernel [Finite V] [Finite Q] {g:Artin (adj X)} {x y:V}
    (path:Path (refined X) x g y) (trivial:labelHom X g=1) : τ g=1 := by
  have lift:=voltage_path X τ path
  rw [trivial] at lift
  have e:=path_action (voltageCover X τ) lift
  simpa using congrArg Prod.snd e

theorem faithful_path [Finite L] [Finite V] {g:Artin (adj X)} {x y:V}
    (path:Path (refined X) x g y) (trivial:labelHom X g=1) : g=1 := by
  by_contra ne
  have rf:=(WellNestedWordProblem.MalnormalSpecialQuotients.Artin.good_artin (Hyperplane X) (adj X)).1
  obtain ⟨K,avoid⟩:=(Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp rf) g ne
  exact avoid ((QuotientGroup.eq_one_iff g).mp (refined_kernel X (QuotientGroup.mk' K.toSubgroup) path trivial))

def loopLabels (o:V):loops (refined X) o→*loops X o :=
  ((labelHom X).comp (loops (refined X) o).subtype).codRestrict _ (fun g=>original_path X g.property)

noncomputable def refinedEquiv [Finite L] [Finite V] (o:V) :
    loops (refined X) o ≃* loops X o := by
  apply MulEquiv.ofBijective (loopLabels X o)
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    have trivial:labelHom X g.val=1:=congrArg Subtype.val hg
    exact Subtype.ext (faithful_path X g.property trivial)
  · intro g
    obtain ⟨k,path,h⟩:=refined_path X g.property
    exact ⟨⟨k,path⟩,Subtype.ext h⟩

#print axioms refinedEquiv
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

