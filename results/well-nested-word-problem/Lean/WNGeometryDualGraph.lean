import WNGeometryDualOrientations
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Card

/-! The Sageev graph on consistent orientations of the translated
halfspaces. Flipping a minimal discrepant halfspace gives a shortest
path, so distance counts the unoriented walls on which two choices differ. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
variable {G:Type} [GroupLaw G]
attribute [local instance] Electric.Combing.toGroup
variable {seeds:List (Set G)}

def dualGraph (seeds:List (Set G)) : SimpleGraph (Orientation seeds) where
  Adj := Orientation.adjacent
  symm := by
    constructor; rintro a b ⟨U,f,r⟩
    exact ⟨Uᶜ,r,by simpa using f⟩
  loopless := ⟨fun a h=>by obtain ⟨U,f,_⟩ := h; simpa using f⟩

private theorem eq_of_included {a b:Orientation seeds} (le:a.chosen⊆b.chosen) : a=b := by
  have reverse : b.chosen⊆a.chosen := by
    intro U h; by_contra no
    have wf := b.contained h
    have opp := (a.opposite U wf).mpr no
    exact (b.opposite U wf).mp (le opp) h
  have eq := Set.Subset.antisymm le reverse
  cases a; cases b; congr

/-- A minimal halfspace on which source and target disagree can be
flipped without breaking coherence. -/
theorem flip_toward {a b:Orientation seeds} (finite:(a.chosen\b.chosen).Finite) (different:a≠b) :
    ∃u:Orientation seeds,∃h∈a.chosen\b.chosen,(dualGraph seeds).Adj a u ∧ u.chosen\b.chosen=(a.chosen\b.chosen)\{h} := by
  classical
  have non : (a.chosen\b.chosen).Nonempty := by
    by_contra empty
    exact different (eq_of_included (fun x hx=>by by_contra out; exact empty ⟨x,hx,out⟩))
  obtain ⟨h,hmem,minim⟩ := finite.exists_minimal non
  have source : h∈a.chosen := hmem.1
  have target : h∉b.chosen := hmem.2
  have belongs := a.contained source
  have opposite := (b.opposite h belongs).mpr target
  have oldOpp : hᶜ∉a.chosen := fun e=>(a.opposite h belongs).mp e source
  have distinct : h≠hᶜ := fun e=>oldOpp (e ▸ source)
  let select (V:Set G) := (V∈a.chosen ∧ V≠h) ∨ V=hᶜ
  have outside (V:Set G) (sel:V∈a.chosen) (ne:V≠h) : ∃x∈V,x∉h := by
    by_contra! subset
    have incl : V⊆h := subset
    have notTarget : V∉b.chosen := by
      intro inB
      obtain ⟨x,hv,hout⟩ := b.coherent V inB hᶜ opposite
      exact hout (incl hv)
    exact ne (Set.Subset.antisymm incl (minim ⟨sel,notTarget⟩ incl))
  let u : Orientation seeds := {
    chosen := select
    contained := by rintro V (⟨hv,_⟩|rfl); exact a.contained hv; exact closed_compl seeds belongs
    opposite := by
      intro V hw
      change select Vᶜ ↔ ¬select V
      by_cases same:V=h
      · subst V; simp [select,distinct,distinct.symm,source,oldOpp]
      by_cases comp:V=hᶜ
      · subst V; simp [select,distinct,distinct.symm,source,oldOpp]
      have no1 : Vᶜ≠h := fun e=>comp (by simpa using congrArg Compl.compl e)
      have no2 : Vᶜ≠hᶜ := fun e=>same (by simpa using congrArg Compl.compl e)
      simp [select,same,comp,no1,no2,a.opposite V hw]
    coherent := by
      rintro V (⟨sv,nv⟩|rfl) W (⟨sw,nw⟩|rfl)
      · exact a.coherent V sv W sw
      · exact outside V sv nv
      · obtain ⟨x,hw,hx⟩ := outside W sw nw; exact ⟨x,hx,hw⟩
      · exact b.coherent _ opposite _ opposite }
  refine ⟨u,h,hmem,⟨h,?_,?_⟩,?_⟩
  · ext V
    change (V∈a.chosen ∧ ¬select V) ↔ V=h
    by_cases isH:V=h <;> simp [isH,select,distinct,source] <;> tauto
  · ext V
    change (select V ∧ V∉a.chosen) ↔ V=hᶜ
    by_cases isH:V=hᶜ <;> simp [isH,select,oldOpp] <;> tauto
  · ext V
    change (select V ∧ V∉b.chosen) ↔ (V∈a.chosen ∧ V∉b.chosen) ∧ V≠h
    by_cases isH:V=hᶜ
    · simp [isH,select,oldOpp,opposite]
    · simp [select,isH]; tauto

theorem exact_walk (a b:Orientation seeds) (finite:(a.chosen\b.chosen).Finite) :
    ∃p:(dualGraph seeds).Walk a b,p.length=(a.chosen\b.chosen).ncard := by
  classical
  by_cases same:a=b
  · subst b; exact ⟨.nil,by simp⟩
  obtain ⟨u,h,mem,adj,eq⟩ := flip_toward finite same
  have smaller : (u.chosen\b.chosen).ncard<(a.chosen\b.chosen).ncard := by
    rw [eq]; exact Set.ncard_sdiff_singleton_lt_of_mem mem finite
  obtain ⟨p,hp⟩ := exact_walk u b (eq ▸ finite.sdiff)
  refine ⟨.cons adj p,?_⟩
  rw [SimpleGraph.Walk.length_cons,hp,eq,Set.ncard_sdiff_singleton_add_one mem finite]
termination_by (a.chosen\b.chosen).ncard

theorem walk_bound {a b:Orientation seeds} (p:(dualGraph seeds).Walk a b) :
    (a.chosen\b.chosen).Finite ∧ (a.chosen\b.chosen).ncard≤p.length := by
  induction p with
  | nil => simp
  | @cons a c b edge tail ih =>
    obtain ⟨h,ac,_⟩ := edge
    have sub : a.chosen\b.chosen ⊆ {h}∪(c.chosen\b.chosen) := by
      rintro U ⟨hu,no⟩
      by_cases mem:U∈c.chosen
      · exact .inr ⟨mem,no⟩
      · exact .inl (ac ▸ (show U∈a.chosen\c.chosen from ⟨hu,mem⟩))
    have fin := (Set.finite_singleton h).union ih.1
    have est := (Set.ncard_le_ncard sub fin).trans (Set.ncard_union_le {h} (c.chosen\b.chosen))
    refine ⟨fin.subset sub,?_⟩
    change (a.chosen\b.chosen).ncard ≤ tail.length+1
    simp only [Set.ncard_singleton] at est
    omega

theorem distance_eq_walls (a b:Orientation seeds) (finite:(a.chosen\b.chosen).Finite) :
    (dualGraph seeds).dist a b=(a.chosen\b.chosen).ncard := by
  obtain ⟨p,length⟩ := exact_walk a b finite
  have upper := (dualGraph seeds).dist_le p
  rw [length] at upper
  obtain ⟨q,short⟩ := (show (dualGraph seeds).Reachable a b from ⟨p⟩).exists_walk_length_eq_dist
  exact le_antisymm upper (short ▸ (walk_bound q).2)

#print axioms distance_eq_walls
end WellNestedWordProblem.Geometry.Walls
