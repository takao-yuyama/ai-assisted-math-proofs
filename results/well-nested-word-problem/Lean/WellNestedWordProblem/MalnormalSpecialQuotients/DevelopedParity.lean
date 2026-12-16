import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCarrierArrangement
import Mathlib.Data.Finset.SymmDiff

/-! Transporting the signature on a single invariant wall
colour adds a translated signature by symmetric difference.
Its cardinality modulo two therefore gives a homomorphism to
the two-element group before any chamber is chosen. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open scoped symmDiff
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G L I:Type} [GroupLaw G] [Group L] {seeds:List (Set G)}
variable (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))

def embedShift (g:G):Set G↪Set G:=
  ⟨shifted g,fun _ _ e=>by simpa only [shift_inv_shift] using congrArg (shifted g⁻¹) e⟩

def root:Region o:=⟨o,.refl _⟩
theorem root_code (W:Set (Set G)):code o W (root o)=∅:=by
  ext U;rw [in_code];simp [root]

theorem trans_code (g:G) (W:Set (Set G)) (stable:∀U,shifted g U∈W ↔ U∈W) (x:Region o):
    code o W (regionMove o conn g x)=code o W (regionMove o conn g (root o)) ∆ (code o W x).map (embedShift g):=by
  classical
  ext u
  let U:=shifted g⁻¹ u
  have eq:shifted g U=u:=shift_shift_inv g u
  have sel (v:V seeds):u∈(translateChoice g v).chosen ↔ U∈v.chosen:=Iff.rfl
  have wall:(u∈W) ↔ U∈W:=eq ▸ stable U
  have push:u∈(code o W x).map (embedShift g) ↔ U∈code o W x:=by
    constructor
    · intro h
      obtain ⟨v,hv,e⟩:=Finset.mem_map.mp h
      have target:(embedShift g) v=(embedShift g) U:=e.trans eq.symm
      exact (embedShift g).injective target ▸ hv
    · exact fun h=>Finset.mem_map.mpr ⟨U,h,eq⟩
  rw [Finset.mem_symmDiff,push,in_code,in_code,in_code]
  change (u∈W ∧ ¬(u∈o.chosen ↔ u∈(translateChoice g x.val).chosen)) ↔
    (u∈W ∧ ¬(u∈o.chosen ↔ u∈(translateChoice g o).chosen)) ∧ ¬(U∈W ∧ ¬(U∈o.chosen ↔ U∈x.val.chosen)) ∨
    (U∈W ∧ ¬(U∈o.chosen ↔ U∈x.val.chosen)) ∧ ¬(u∈W ∧ ¬(u∈o.chosen ↔ u∈(translateChoice g o).chosen))
  rw [sel,sel,wall];tauto

theorem mod_card {α:Type} [DecidableEq α] (s t:Finset α):((s ∆ t).card:ZMod 2)=(s.card:ZMod 2)+t.card:=by
  have dis:Disjoint (s\t) (t\s):=Finset.disjoint_left.mpr (fun _ h k=>(Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1)
  have add:(s ∆ t).card=(s\t).card+(t\s).card:=Finset.card_union_of_disjoint dis
  have a: (s∩t).card ≤ s.card:=Finset.card_le_card Finset.inter_subset_left
  have b: (s∩t).card ≤ t.card:=Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm t s] at add
  have eq:(s ∆ t).card+2*(s∩t).card=s.card+t.card:=by omega
  have cast:=congrArg (fun n:Nat=>(n:ZMod 2)) eq
  have zero : (2:ZMod 2)=0:=by decide
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,zero,ZMod.natCast_self,zero_mul,add_zero] using cast

variable (φ:L→*G) (W:I→Set (Set G)) (inv_:∀g:L,∀i U,shifted (φ g) U∈W i ↔ U∈W i)
def addParity:L→*Multiplicative (I→ZMod 2) where
  toFun g:=Multiplicative.ofAdd (fun i=>((code o (W i) (regionMove o conn (φ g) (root o))).card:ZMod 2))
  map_one':=by
    apply congrArg Multiplicative.ofAdd;funext i
    change ((code o (W i) (regionMove o conn (φ 1) (root o))).card:ZMod 2)=0
    have eq:regionMove o conn (φ 1) (root o)=root o:=Subtype.ext (by rw [map_one];exact translateChoice_one o)
    rw [eq,root_code];rfl
  map_mul' g h:=by
    apply congrArg Multiplicative.ofAdd;funext i
    let x:=regionMove o conn (φ h) (root o)
    have eq:regionMove o conn (φ (g*h)) (root o)=regionMove o conn (φ g) x:=Subtype.ext (by rw [map_mul];exact (translateChoice_mul ..).symm)
    change ((code o (W i) (regionMove o conn (φ (g*h)) (root o))).card:ZMod 2)=_
    rw [eq,trans_code o conn _ _ (inv_ g i),mod_card,Finset.card_map];rfl

#print axioms addParity
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
