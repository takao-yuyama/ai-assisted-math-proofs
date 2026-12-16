import WNSurfaceGraphWreathSeams
import WNSurfaceGraphSchreierLabels
namespace WellNestedWordProblem.SurfaceGraph.Count
open RegularWreathProduct WellNestedWordProblem.SurfaceGraph.Schreier
variable {P V E Q B:Type} [Group P] [Group Q] [Finite Q] [Finite V] [Finite E] [Finite B]

abbrev Lamp := Multiplicative (ZMod 2)
theorem lamps : Nat.card Lamp=2 := by change Nat.card (ZMod 2)=2; simp

theorem rank_estimate (s:Seams P V E) (ρ:P→*Q) (f:FreeGroup B≃*P) :
    Nat.card B*Nat.card Q≤Nat.card (s.Tests ρ) := by
  let lift (z:B×Q→Lamp) : P→*Lamp ≀ᵣ Q :=
    (travel (ρ.comp f.toMonoidHom) (fun e=>z (e.2,e.1))).comp f.symm.toMonoidHom
  have above (z:B×Q→Lamp) : rightHom.comp (lift z)=ρ := by
    ext x
    change (travel (ρ.comp f.toMonoidHom) (fun e:Edge Q B=>z (e.2,e.1)) (f.symm x)).right=ρ x
    rw [travel_right]; simp
  let enc (z:B×Q→Lamp) := s.record ρ (lift z)
  have inj : Function.Injective enc := by
    intro v w eq
    have hom := s.faithful ρ _ _ (above v) (above w) eq
    funext x
    obtain ⟨i,q⟩ := x
    have test := congrArg (fun h:P→*Lamp ≀ᵣ Q=>(h (f (FreeGroup.of i))).left q) hom
    simpa [lift,travel] using test
  classical
  have cnt:=Nat.card_le_card_of_injective enc inj
  rw [Nat.card_fun,Nat.card_fun,lamps,Nat.card_prod] at cnt
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cnt

theorem orbit_budget (s:Seams P V E) (ρ:P→*Q) (large:∀e,Nat.card E<orderOf (ρ (s.rim e))) :
    Nat.card (s.Tests ρ)<(Nat.card V+1)*Nat.card Q := by
  classical
  let _ : Fintype E := Fintype.ofFinite _
  let orbits (e:E):=Nat.card (Components (ρ (s.rim e)))
  let d:=Nat.card E+1
  have bound (e:E) : d*orbits e≤Nat.card Q := by
    have eq := Nat.card_congr (positions (ρ (s.rim e)))
    rw [Nat.card_prod,Nat.card_fin,mul_comm] at eq
    rw [←eq]
    apply Nat.mul_le_mul_right
    exact large e
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun e _=>bound e)
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card] at total
  have positive:0<Nat.card Q := Nat.card_pos
  have small : ∑e,orbits e<Nat.card Q := by
    by_contra! h
    have miss := Nat.mul_le_mul_left d h
    dsimp [d] at total miss
    nlinarith
  change Nat.card ((V×Q) ⊕ ((e:E)×Components (ρ (s.rim e))))<_
  rw [Nat.card_sum,Nat.card_prod,Nat.card_sigma,Nat.add_mul,one_mul]
  exact Nat.add_lt_add_left small _

theorem rank_bound (s:Seams P V E) (ρ:P→*Q) (f:FreeGroup B≃*P)
    (large:∀e,Nat.card E<orderOf (ρ (s.rim e))) : Nat.card B≤Nat.card V := by
  have b := (rank_estimate s ρ f).trans_lt (orbit_budget s ρ large)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right b)

#print axioms rank_bound
end WellNestedWordProblem.SurfaceGraph.Count
