import WellNestedWordProblem.CubicalGeometry.FillingCutGeometry

/-! Actual electric paths and charges of boundary letters. Ordinary
letters use only ordinary edges; a nontrivial peripheral letter is a
single edge carrying its prescribed translated tag. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

private theorem peripheral_arc (m : Marking ev) (P : I → Subgroup G) (x : G) (i : I) (h : P i) (hne : h≠1) :
    ∃a : TaggedArc m P, a.path.first=x ∧ a.path.last=x*(h:G) ∧ a.path.n=1 ∧
      ∀j,a.tag j=some (representative P i x) := by
  have ne : x≠x*(h:G) := by
    intro eq; apply hne; exact Subtype.ext (mul_left_cancel (by simpa using eq.symm : x*(h:G)=x*1))
  apply unit_step m P x _ _ ne
  refine ⟨rfl,?_⟩
  exact congrArg (Coset.mk i) (QuotientGroup.mk_mul_of_mem x h.property)

noncomputable def link (m : Marking ev) (x : G) : Letter P → List (TaggedArc m P)
  | .ordinary g => (ordinary_sides m P x (x*g)).choose
  | .peripheral i h => by
    classical
    exact if hn : h=1 then [] else [(peripheral_arc m P x i h hn).choose]

def Small (m : Marking ev) : Letter P → Prop
  | .ordinary g => m.norm.len g≤1
  | .peripheral _ _ => True

noncomputable def siteCharge (u : Coset P) (f : G → ℤ) (s : G × Letter P) : ℤ := by
  classical
  exact if Tape.siteTag s=some u then f (s.1*s.2.value)-f s.1 else 0

theorem link_walk (x : G) (a : Letter P) : Chain x (x*a.value) (link m x a) := by
  classical
  cases a with
  | ordinary g => exact (ordinary_sides m P x (x*g)).choose_spec.1
  | peripheral i h =>
    by_cases hn : h=1
    · simp [link,hn,Letter.value,Chain]
    · obtain ⟨src,dst,_,_⟩ := (peripheral_arc m P x i h hn).choose_spec
      simpa [link,hn,Letter.value,Chain] using And.intro src dst

theorem link_length (x : G) (a : Letter P) (small : Small m a) : (link m x a).length≤1 := by
  classical
  cases a with
  | ordinary g =>
    have l := (ordinary_sides m P x (x*g)).choose_spec.2.1
    exact l.le.trans ((MullerSchupp.CenterGeometry.dist_offset m.norm x g).trans_le small)
  | peripheral i h => by_cases hn : h=1 <;> simp [link,hn]

theorem link_whole (x : G) (a : Letter P) (u : Coset P) : ∀e∈link m x a, Whole u e := by
  classical
  cases a with
  | ordinary g => exact fun e he bad => (bad ((ordinary_sides m P x (x*g)).choose_spec.2.2 u e he)).elim
  | peripheral i h =>
    by_cases hn : h=1
    · simp [link,hn]
    · intro e mem _
      obtain rfl := List.mem_singleton.mp (by simpa only [link,dif_neg hn] using mem)
      exact (peripheral_arc m P x i h hn).choose_spec.2.2.1

theorem link_charge (x : G) (a : Letter P) (u : Coset P) (f : G → ℤ) :
    Charges u f (link m x a)=siteCharge u f (x,a) := by
  classical
  cases a with
  | ordinary g =>
    have van : ∀ e∈link m x (.ordinary g : Letter P), charge u f e=0 := by
      intro e he
      have safe := (ordinary_sides m P x (x*g)).choose_spec.2.2 u e he
      have no : ¬(e.path.n=1 ∧ e.tag 0=some u) := fun h => safe 0 (by omega) h.2
      simp [charge,no]
    have eq : Charges u f (link m x (.ordinary g : Letter P))=0 := List.sum_eq_zero (by simpa using van)
    simpa [siteCharge,Tape.siteTag] using eq
  | peripheral i h =>
    by_cases hn : h=1
    · simp [link,hn,siteCharge,Letter.value,Tape.siteTag]
    · obtain ⟨start,stop,n,tag⟩ := (peripheral_arc m P x i h hn).choose_spec
      simp [link,hn,charge,siteCharge,Tape.siteTag,tag,n,start,stop,Letter.value]

#print axioms link_charge
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
