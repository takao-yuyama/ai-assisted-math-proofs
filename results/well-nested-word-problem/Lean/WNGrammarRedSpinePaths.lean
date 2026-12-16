import WNGrammarRedSpine
import WNBranchInterpolation

namespace WellNestedWordProblem.OrderedBranch.TwoRows
open WellNestedMCFG WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathCoefficients.Branch
variable {T N G:Type} [Group G]

def node {Γ:Grammar T N} (q:Productive Γ) : Vertex Γ := ⟨q.val.val.head,Or.inr (Or.inl ⟨q,rfl⟩)⟩
noncomputable def bottom {Γ:Grammar T N} (q:Productive Γ) := evalTerms q.property.choose q.val.val.terms

theorem Spine.named {Γ:Grammar T N} {a:N} {xs:Tuple T} (sp:Spine Γ a xs) : a∈names Γ := by
  cases sp with
  | base p => exact (node p).property
  | extend p _ _ => exact (node p).property

theorem spine_path {Γ:Grammar T N} (wn:Γ.WellNested) (e:T→G) (k:ℕ)
    (bound:∀v:Vertex Γ,Γ.arity v.val≤k) {a:N} {xs:Tuple T} (sp:Spine Γ a xs) :
    ∃(q:Productive Γ) (L:Linear G (Fin k)),
      Graph.Path (source Γ) (target Γ) (label wn e k) ⟨a,sp.named⟩ (node q) L ∧
      ∀i:Fin k,(L.row i).value (values e k (bottom q))=values e k xs i := by
  induction sp with
  | base p =>
    refine ⟨p,1,.empty (node p),?_⟩
    intro i; change 1*_*1=_; simp [bottom]
  | @extend p j r smaller ih =>
    obtain ⟨q,L,path,data⟩ := ih
    let edge:Slot Γ := ⟨p,j⟩
    refine ⟨q,(label wn e k edge)*L,.step edge path,?_⟩
    intro i
    change (Raw.substitute _ _).value _=_
    rw [Raw.value_substitute,funext data]
    have pair := compiled_plug e k (layer p.val.val j.val p.property.choose)
      (show (indices _).Nodup from (layer_order wn _ p.val.property j.val j.isLt _ ▸ List.nodup_range))
      r (smaller.derives.arity.trans_le (bound (target Γ edge))) i
    rw [layer_plug _ _ _ (by simpa only [←p.property.choose_spec.length_eq] using j.isLt)] at pair
    exact pair

#print axioms spine_path
end WellNestedWordProblem.OrderedBranch.TwoRows
