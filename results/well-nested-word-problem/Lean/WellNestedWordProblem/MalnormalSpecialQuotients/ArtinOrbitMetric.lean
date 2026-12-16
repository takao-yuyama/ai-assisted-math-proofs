import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralModel
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitalSuperconvexity

/-! The complete set of sites in a compact local Salvetti
development is quasi-isometric to the given marked loop group.
The selected inverse fixes the orbit of the basepoint exactly. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section
def inclusion {G L V : Type} [Group G] {E : L → L → Prop}
    (X : Local E V) (o : V) (e : G ≃* loops X o) : G →* Artin E :=
  (loops X o).subtype.comp e.toMonoidHom

variable {G L V T:Type} [GroupLaw G] [Fintype L] [Finite V] {E:L→L→Prop} {ev:T→G}
variable (X:Local E V) (o:V) (e:G≃*loops X o)

def orbitPoint (g:G):sites X o:=⟨inclusion X o e g,o,(e g).property⟩
theorem point_injective:Function.Injective (orbitPoint X o e):=by
  intro x y h
  apply e.injective
  exact Subtype.ext (congrArg (fun p:sites X o=>p.val) h)

theorem selection:∃(A:Nat) (s:sites X o→G),(∀g:G,s (orbitPoint X o e g)=g) ∧
    ∀v,(metric X o).d v (orbitPoint X o e (s v))≤A:=by
  classical
  let D:=metric X o
  let root:=orbitPoint X o e 1
  let r (w:V):sites X o:=if w=o then root else if h:∃z:sites X o,proj X o z=w then h.choose else root
  have same (v:sites X o):proj X o (r (proj X o v))=proj X o v:=by
    unfold r
    by_cases at_:proj X o v=o
    · rw [if_pos at_,at_];exact proj_of_path X _ ((e 1).property)
    · have ex:∃z:sites X o,proj X o z=proj X o v:=⟨v,rfl⟩
      rw [if_neg at_,dif_pos ex];exact ex.choose_spec
  let group (v:sites X o):loops X o:=⟨v.val*(r (proj X o v)).val⁻¹,by
    have h:=reaches X o (r (proj X o v))
    rw [same v] at h
    exact (reaches X o v).append h.reverse⟩
  let s (v:sites X o):G:=e.symm (group v)
  letI:=Fintype.ofFinite V
  let A:=Finset.univ.sup (fun p:V=>size E (r p).val)
  have value (v:sites X o):inclusion X o e (s v)=v.val*(r (proj X o v)).val⁻¹:=by
    change (e (e.symm (group v))).val=_
    rw [e.apply_symm_apply]
  refine ⟨A,s,?_,?_⟩
  · intro g
    apply e.injective
    apply Subtype.ext
    change inclusion X o e (s (orbitPoint X o e g))=_
    rw [value,proj_of_path X (orbitPoint X o e g) (e g).property]
    have eq:r o=root:=by simp [r]
    rw [eq]
    simp [root,orbitPoint,inclusion]
  · intro v
    change size E (v.val⁻¹*inclusion X o e (s v))≤A
    rw [value,inv_mul_cancel_left,size_inv]
    exact Finset.le_sup (f:=fun p:V=>size E (r p).val) (Finset.mem_univ _)

theorem orbit_lip (m:Marking ev):∃K:Nat,∀g h:G,(metric X o).d (orbitPoint X o e g) (orbitPoint X o e h)≤K*(wordDistance m).d g h:=by
  classical
  let φ:=inclusion X o e
  let K:=m.letters.toFinset.sup (fun a=>size E (φ (ev a)))
  have bound (w:List T):size E (φ (MullerSchupp.GrammarDifferences.read ev w))≤K*w.length:=by
    induction w with
    | nil=>simp [MullerSchupp.GrammarDifferences.read,show GroupLaw.one=(1:G) from rfl]
    | cons a w ih=>
      change size E (φ (ev a * MullerSchupp.GrammarDifferences.read ev w))≤K*(w.length+1)
      rw [map_mul,mul_add,mul_one]
      have one:=Finset.le_sup (f:=fun a=>size E (φ (ev a))) (List.mem_toFinset.mpr (m.all a))
      exact (size_mul E _ _).trans (by omega)
  refine ⟨K,?_⟩
  intro g h
  obtain ⟨w,ew,len⟩:=m.shortest (g⁻¹*h)
  change size E ((φ g)⁻¹*φ h)≤K*m.norm.len (g⁻¹*h)
  rw [←map_inv,←map_mul,←len,←ew]
  exact bound w

theorem orbit_proper (m:Marking ev) (R:Nat):∃B:Nat,∀g h:G,(metric X o).d (orbitPoint X o e g) (orbitPoint X o e h)≤R→(wordDistance m).d g h≤B:=by
  classical
  let D:=metric X o
  let v:=orbitPoint X o e
  have fin: {g:G|D.d (v 1) (v g)≤R}.Finite:=(ball_finite X o (v 1) R).preimage (point_injective X o e).injOn
  let F:=fin.toFinset
  refine ⟨F.sup (fun g=>m.norm.len g),?_⟩
  intro g h le
  have inside:(g⁻¹*h)∈F:=by
    apply fin.mem_toFinset.mpr
    change size E ((inclusion X o e 1)⁻¹*(inclusion X o e (g⁻¹*h)))≤R
    change size E (((inclusion X o e) g)⁻¹*(inclusion X o e h))≤R at le
    simpa using le
  exact Finset.le_sup (f:=fun a=>m.norm.len a) inside

#print axioms selection
#print axioms orbit_proper
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development
