import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.PiLex

/-! The lexicographically least representative of every value class of a
Presburger-definable comparison has a semilinear graph in every finite
dimension. The values of the compared map can be from any type. -/
namespace WNPlane.Transversal
variable {r : ℕ} {Y M : Type} [AddCommMonoid M] [AddMonoid.FG M]

abbrev Vec (r : ℕ) := Fin r → ℕ

def atCoord {r : ℕ} (i : Fin r) : Vec r →+ ℕ where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem eq_set (f g : M →+ ℕ) : IsSemilinearSet {x | f x=g x} := by
  simpa only [zero_add] using isSemilinearSet_setOfPred_eq 0 0 f g

private theorem lt_set (f g : M →+ ℕ) : IsSemilinearSet {x | f x<g x} := by
  let fst := AddMonoidHom.fst M ℕ
  let snd := AddMonoidHom.snd M ℕ
  let eq := isSemilinearSet_setOfPred_eq 1 0 (f.comp fst + snd) (g.comp fst)
  have im := eq.image fst
  convert im using 1
  ext x
  change f x<g x ↔ ∃ z : M×ℕ, 1+(f z.1+z.2)=0+g z.1 ∧ z.1=x
  constructor
  · intro h; exact ⟨(x,g x-f x-1),by dsimp; omega,rfl⟩
  · rintro ⟨⟨a,b⟩,h,rfl⟩; dsimp at *; omega

theorem lex_semilinear (f g : M →+ Vec r) :
    IsSemilinearSet {x | toLex (f x) < toLex (g x)} := by
  let eq (i : Fin r) := {x : M | f x i=g x i}
  let lt (i : Fin r) := {x : M | f x i<g x i}
  have he (i : Fin r) : IsSemilinearSet (eq i) := eq_set ((atCoord i).comp f) ((atCoord i).comp g)
  have hs (i : Fin r) : IsSemilinearSet (lt i) := lt_set ((atCoord i).comp f) ((atCoord i).comp g)
  let parts (i : Fin r) := ((⋂ j : {j : Fin r // j < i},eq j) ∩ lt i)
  have hpart (i : Fin r) : IsSemilinearSet (parts i) := (IsSemilinearSet.iInter fun j : {j : Fin r // j < i} => he j.val).inter (hs i)
  convert IsSemilinearSet.iUnion hpart using 1
  ext x
  change (∃ i : Fin r, (∀j, j < i → f x j=g x j) ∧ f x i<g x i) ↔ _
  simp [parts,eq,lt]

def Canonical (F : Vec r→Y) (x y : Vec r) :=
  F x=F y ∧ ∀z, F x=F z → ¬toLex z<toLex y

theorem exists_unique (F : Vec r→Y) (x : Vec r) : ∃! y, Canonical F x y := by
  let S : Set (Lex (Vec r)) := {y | F x=F (ofLex y)}
  have ne : S.Nonempty := ⟨toLex x,rfl⟩
  obtain ⟨a,ha,least⟩ := (wellFounded_lt (α := Lex (Vec r))).has_min S ne
  refine ⟨ofLex a,⟨ha,fun z hz => least (toLex z) hz⟩,?_⟩
  intro y hy
  have h₁ : ¬toLex y<a := least _ hy.1
  have h₂ : ¬a<toLex y := hy.2 (ofLex a) ha
  exact congrArg ofLex (le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁))

noncomputable def representative (F : Vec r→Y) (x : Vec r) : Vec r := (exists_unique F x).choose

theorem represents (F : Vec r→Y) (x : Vec r) : Canonical F x (representative F x) :=
  (exists_unique F x).choose_spec.1

theorem canonical_iff (F : Vec r→Y) (x y : Vec r) : Canonical F x y ↔ representative F x=y :=
  ⟨fun h => ((exists_unique F x).choose_spec.2 _ h).symm,fun e => e ▸ represents F x⟩

theorem representative_eq (F : Vec r→Y) (x y : Vec r) :
    representative F x=representative F y ↔ F x=F y := by
  constructor
  · intro h
    exact (represents F x).1.trans ((congrArg F h).trans (represents F y).1.symm)
  · intro h
    apply (canonical_iff F x _).mp
    simpa [Canonical,h] using represents F y

theorem graph_semilinear (F : Vec r→Y) (h : IsSemilinearSet {p : Vec r × Vec r | F p.1=F p.2}) :
    IsSemilinearSet {p : Vec r × Vec r | representative F p.1=p.2} := by
  let V := Vec r
  let left := AddMonoidHom.fst V V
  let right := AddMonoidHom.snd V V
  let xy := AddMonoidHom.fst (V×V) V
  let z := AddMonoidHom.snd (V×V) V
  let x := left.comp xy
  let y := right.comp xy
  have bad := ((h.preimage (x.prod z)).inter (lex_semilinear z y)).image xy
  have out := h.sdiff bad
  convert out using 1
  ext pair
  change representative F pair.1=pair.2 ↔ _
  rw [←canonical_iff]
  change Canonical F pair.1 pair.2 ↔ (F pair.1=F pair.2 ∧ ¬ ∃ p : (V×V)×V, (F p.1.1=F p.2 ∧ toLex p.2<toLex p.1.2) ∧ p.1=pair)
  constructor
  · rintro ⟨e,min⟩; refine ⟨e,?_⟩
    rintro ⟨⟨u,v⟩,⟨eq,lt⟩,rfl⟩; exact min v eq lt
  · rintro ⟨e,hb⟩
    exact ⟨e,fun v eq lt => hb ⟨(pair,v),⟨eq,lt⟩,rfl⟩⟩

#print axioms graph_semilinear
end WNPlane.Transversal
