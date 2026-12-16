import WNExchangeIndexedCoefficients
import WNExchangeRoleLaw
import WNExchangeFieldBaseline

/-! Realize the grammar's field model from a fixed baseline of the original
one-variable equation. Every replacement is a one-coordinate translation,
and success at all corners gives the actual uniform tree substitutions. -/
namespace WellNestedWordProblem.Exchange.DonorModel
open WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.RoleLaw WellNestedWordProblem.Exchange.PaddedModel WellNestedWordProblem.Exchange.IndexedChanges WellNestedWordProblem.Exchange.RenderedFamily
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.GrammarCorners WellNestedWordProblem.Exchange.CompiledExpansion WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.NodeFields
open WellNestedWordProblem.Exchange.ExpansionTest (tailValue)
variable {d : Nat} {sg : Fin d→Bool} {g : Grid d sg} {T G H X : Type} [Group G]
abbrev R (g : Grid d sg) := Role (Node g) (Col g)

def nodeList (g : Grid d sg) : List (Node g) := (WellNestedWordProblem.Exchange.NodeFields.nodes g.tree).attach
def list (g : Grid d sg) := sequence (nodeList g) (List.finRange g.m)

theorem covers (j : R g) : j∈list g := WellNestedWordProblem.Exchange.RoleLaw.covers _ _ (fun _ => List.mem_attach ..) (List.mem_finRange ·) j
theorem nodup (g : Grid d sg) : (list g).Nodup := WellNestedWordProblem.Exchange.RoleLaw.distinct _ _ ((WellNestedWordProblem.Exchange.NodeFields.unique g.tree).attach) (List.nodup_finRange _)

def x₀ (f : R g→X→G) (bs : R g→X) := ((list g).map (fun j => f j (bs j))).prod

def values (f Z : R g→X→G) (bs : R g→X) (first : H→G) (cs : H→Fin d→G) : Values g G H X (X×X) where
  coeff h := WellNestedWordProblem.Exchange.IndexedCoefficients.coeff (x₀ f bs) (x₀ f bs*first h) sg (cs h)
  change j := Z (.inr (.inl j))
  aux p x := (Z (.inl p) x.1,Z (.inr (.inr p)) x.2)

def test (f : R g→X→G) (first : H→G) (cf : H→Fin d→G) (goal : H→G) (h : H) (a : R g→X) :=
  equation ((true,first h)::WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (cf h)) ((list g).map (fun j => f j (a j))).prod=goal h

def scale (g : Grid d sg) := (2*(list g).length+2)+(d+2)*((list g).length+1)

theorem bounded (e : T→G) (r : Nat) (f Z : R g→X→G) (bs : R g→X) (first : H→G) (cf : H→Fin d→G)
    (fr : ∀j x,Radius e r (f j x)) (head : ∀h,Radius e r (first h)) (coeffs : ∀h j,Radius e r (cf h j))
    (translated : ∀j∈list g,∃pre : List (R g),pre.Sublist (list g) ∧ ∀x,Z j x=conjugate
      (1*(pre.map (fun t => f t (bs t))).prod) (f j x*(f j (bs j))⁻¹)) :
    Bounded (values f Z bs first cf) e (scale g*r) := by
  let t := (list g).length
  have prefix_radius (xs : List (R g)) (sub : xs.Sublist (list g)) : Radius e (t*r) ((xs.map (fun j => f j (bs j))).prod) := by
    have h := WellNestedWordProblem.Exchange.Radius.product xs (fun j => f j (bs j)) (fun _ => r) (fun j _ => fr j _)
    simp only [List.map_const',List.sum_replicate_nat] at h
    exact h.mono (Nat.mul_le_mul_right r sub.length_le)
  have bx : Radius e (t*r) (x₀ f bs) := prefix_radius _ (.refl _)
  have change (j : R g) (x : X) : Radius e (scale g*r) (Z j x) := by
    obtain ⟨ps,sub,yes⟩ := translated j (covers j)
    rw [yes,one_mul]
    have u := prefix_radius ps sub
    apply ((u.mul ((fr j x).mul (fr j (bs j)).inv)).mul u.inv).mono
    change t*r+(r+r)+t*r≤((2*t+2)+(d+2)*(t+1))*r
    calc
      _=(2*t+2)*r := by ring
      _≤_ := Nat.mul_le_mul_right r (Nat.le_add_right _ _)
  refine ⟨?_,fun i x => change _ x,fun i z => ⟨change _ z.1,change _ z.2⟩⟩
  intro h j
  apply (WellNestedWordProblem.Exchange.IndexedCoefficients.bound e _ _ sg (cf h) _ _ _ (bx.mul (head h)) bx (coeffs h) j).mono
  change t*r+r+(d+1)*(t*r+r)≤((2*t+2)+(d+2)*(t+1))*r
  nlinarith

theorem successful (e : T→G) (mark : T) (one : e mark=1) (r : Nat) (f Z : R g→X→G) (bs : R g→X)
    (first : H→G) (cf : H→Fin d→G) (goal : H→G) (h : H) (col : Col g→X) (uv : Node g→X×X)
    (bd : Bounded (values f Z bs first cf) e r)
    (computed : ∀donor : R g→X, WellNestedWordProblem.Exchange.AllProducts.alternatives id 1 (pairs (list g) f bs donor)=(list g).map (fun j => Z j (donor j)))
    (all : ∀mask : R g→Bool,test f first cf goal h (fun j => if mask j then joint col uv j else bs j)) :
    Good (model (values f Z bs first cf) e mark r) e (h,col,uv) := by
  let V := values f Z bs first cf
  let a := (nodeList g).map (fun i => Z (.inl i) (uv i).1)
  let b := (List.finRange g.m).map (fun c => Z (.inr (.inl c)) (col c))
  let v := (nodeList g).map (fun i => Z (.inr (.inr i)) (uv i).2)
  let letters := WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (cf h)
  have alt := subproducts (list g) (nodup g) f bs (joint col uv) (first h) letters (goal h) all
  rw [computed] at alt
  have each (t : List G) (sub : t.Sublist (a++b++v)) : t.prod*residual (V.coeff h) sg t.prod=1 := by
    rw [show V.coeff h=WellNestedWordProblem.Exchange.IndexedCoefficients.coeff (x₀ f bs) (x₀ f bs*first h) sg (cf h) from rfl,WellNestedWordProblem.Exchange.IndexedCoefficients.equation]
    exact alt t (by simpa [list,WellNestedWordProblem.Exchange.RoleLaw.sequence,List.map_map,Function.comp_def,a,b,v,joint] using sub)
  have valid := each b ((List.sublist_append_right a b).trans (List.sublist_append_left _ v))
  refine ⟨?_,?_⟩
  · intro p
    change (ops V h uv p).apply (fun _ => b.prod)=b.prod
    by_cases hit : p∈WellNestedWordProblem.Exchange.NodeFields.nodes g.tree
    · let i : Node g := ⟨p,hit⟩
      have mi : i∈nodeList g := List.mem_attach .. 
      have small := subproduct_diagonal (V.coeff h) sg a b v (Z (.inl i) (uv i).1) (Z (.inr (.inr i)) (uv i).2)
        (List.mem_map.mpr ⟨i,mi,rfl⟩) (List.mem_map.mpr ⟨i,mi,rfl⟩) each
      simpa [ops,lookup,hit,V,values,i] using small
    · apply WellNestedWordProblem.Exchange.Expand.diagonal
      simpa [ops,lookup,hit,V,values,residual] using valid
  · rw [tail_value V e mark one r bd h col]; exact valid

#print axioms bounded
#print axioms successful
end WellNestedWordProblem.Exchange.DonorModel
