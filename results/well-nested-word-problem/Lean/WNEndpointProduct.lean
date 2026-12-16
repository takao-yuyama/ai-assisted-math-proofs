import WNEndpointNormalize

/-! The endpoint equation transported to the free product. The partial
products are formed from the identity evaluations of the blue components
and from the fixed red components, in their cyclic order. -/
namespace WellNestedWordProblem.EndpointProduct
variable {H G L : Type} [Group G] [Group L]

def route (ρ : G→*MulAut L) (b : G) : List (L×G)→List L
  | [] => []
  | (w,c)::l => ρ b w :: route ρ (b*c) l

theorem route_eval (ρ : G→*MulAut L) (eval : L→*(H→G))
    (equiv : ∀b w h,eval (ρ b w) h=b*eval w h*b⁻¹) (h : H) (b : G) (l : List (L×G)) :
    eval (route ρ b l).prod h * (b*(l.map Prod.snd).prod)=
      b*(l.map (fun q => eval q.1 h*q.2)).prod := by
  induction l generalizing b with
  | nil => simp [route]
  | cons q l ih =>
    rcases q with ⟨w,c⟩
    simp only [route,List.prod_cons,List.map_cons,map_mul,Pi.mul_apply,equiv]
    rw [show b*(c*(l.map Prod.snd).prod)=(b*c)*(l.map Prod.snd).prod by group,mul_assoc,
      ih (b*c)]
    group

theorem cyclic_identity (ρ : G→*MulAut L) (eval : L→*(H→G)) (faithful : Function.Injective eval)
    (equiv : ∀b w h,eval (ρ b w) h=b*eval w h*b⁻¹)
    (o : H) (l : List (L×G)) (neutral : ∀q∈l,eval q.1 o=1)
    (closed : ∀h,(l.map (fun q => eval q.1 h*q.2)).prod=1) : (route ρ 1 l).prod=1 := by
  have baseline : (l.map Prod.snd).prod=1 := by
    rw [←closed o]
    apply congrArg List.prod
    exact List.map_congr_left (fun q hq => by simp [neutral q hq])
  apply faithful
  ext h
  simpa [baseline,closed] using route_eval ρ eval equiv h 1 l

#print axioms cyclic_identity
end WellNestedWordProblem.EndpointProduct
