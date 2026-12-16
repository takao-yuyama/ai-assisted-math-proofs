import WNGeometryAmalgamChunks
import WNGeometryAmalgamFactorPools

/-! A finite amalgam of two finitely generated virtually free subgroups is
virtually free. An actual finite context-free grammar is built for the
ambiently embedded amalgam before applying the verified Muller–Schupp theorem. -/
namespace WellNestedWordProblem.Geometry.AmalgamGrammar
open WellNestedWordProblem.Geometry.Amalgam
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T U : Type} [Group G]

def unionEval (H J : Subgroup G) (ev:T→H) (fv:U→J) : T⊕U → (H⊔J:Subgroup G) :=
  Sum.elim (fun a=>includeH H J (ev a)) (fun a=>includeJ H J (fv a))

noncomputable def unionMarking (H J : Subgroup G) {ev:T→H} {fv:U→J} (m:Marking ev) (k:Marking fv) :
    Marking (unionEval H J ev fv) where
  letters := m.letters.map Sum.inl ++ k.letters.map Sum.inr
  all := by rintro (a|b) <;> simp [m.all,k.all]
  symmetric := by
    rintro (a|b)
    · obtain ⟨a',e⟩ := m.symmetric a; exact ⟨.inl a',congrArg (includeH H J) e⟩
    · obtain ⟨b',e⟩ := k.symmetric b; exact ⟨.inr b',congrArg (includeJ H J) e⟩
  generates := by
    let μ := unionEval H J ev fv
    have left (w:List T) : read μ (w.map Sum.inl)=includeH H J (read ev w) := by
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (μ (.inl a) * ·) ih
    have right (w:List U) : read μ (w.map Sum.inr)=includeJ H J (read fv w) := by
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (μ (.inr a) * ·) ih
    have spell (l:List (J×H)) : ∃w:List (T⊕U),(read μ w).val=written J H J.subtype H.subtype l := by
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons p l ih =>
        obtain ⟨vw,e⟩ := ih
        obtain ⟨u,eu⟩ := k.generates p.1
        obtain ⟨w,ew⟩ := m.generates p.2
        refine ⟨(u.map Sum.inr ++ w.map Sum.inl)++vw,?_⟩
        simp only [MullerSchupp.GrammarDifferences.read_append,left,right,eu,ew,written_cons,includeH,includeJ]
        exact congrArg ((p.1.val*p.2.val)*·) e
    intro x
    obtain ⟨l,el⟩ := spelling H J x.val x.property
    obtain ⟨w,ew⟩ := spell l
    exact ⟨w,Subtype.ext (ew.trans el)⟩

theorem marked_virtually_free (H J : Subgroup G) [Finite (H⊓J:Subgroup G)]
    (normal:CyclicallyReducedInjects H J) {ev:T→H} {fv:U→J}
    (m:Marking ev) (k:Marking fv) (freeH:IsVirtuallyFree H) (freeJ:IsVirtuallyFree J) :
    IsVirtuallyFree (H⊔J:Subgroup G) := by
  classical
  let D := H⊓J
  obtain ⟨ah,sh,ph,dh,th,gh⟩ := factor_pool H D inf_le_left m freeH
  obtain ⟨aj,sj,pj,dj,tj,gj⟩ := factor_pool J D inf_le_right k freeJ
  let S := (sh++sj)++(ah++aj)
  let alpha : Bool→List G := fun i => if i then aj else ah
  have part (i g) (h:g∈alpha i) : g∈factor H J i := by
    cases i
    · exact ph _ h
    · exact pj _ h
  have both (i g) (h:g∈D) : g∈alpha i := by cases i <;> first | exact dh _ h | exact dj _ h
  have parse (i:Bool) (w:List G) (ok:∀g∈w,g∈alpha i) (edge:value id w∈D) : Tiled id S w := by
    cases i
    · exact (gh w ok edge).mono (fun x hx=>by simp [S,hx])
    · exact (gj w ok edge).mono (fun x hx=>by simp [S,hx])
  let μ := unionEval H J ev fv
  let v (a:T⊕U) := (μ a).val
  let side : T⊕U→Bool := Sum.elim (fun _=>false) (fun _=>true)
  have letter (a:T⊕U) : v a∈alpha (side a) := by cases a with
    | inl t => exact th t
    | inr t => exact tj t
  have inS (a:T⊕U) : v a∈S := by
    cases a with
    | inl t => exact List.mem_append_right _ (List.mem_append_left _ (th t))
    | inr t => exact List.mem_append_right _ (List.mem_append_right _ (tj t))
  let mk (a:T⊕U) : Chunk v S alpha := {
    side := side a
    letters := [v a]
    allowed := by simpa using letter a
    text := [a]
    filled := by simpa using (MullerSchupp.FiniteCFGAssembly.Subst.cons (L:=Fills id v S) (a:=v a)
      (show Fills id v S (v a) [a] from ⟨.letter _ (inS a),value_single ..⟩) MullerSchupp.FiniteCFGAssembly.Subst.nil) }
  have closed (w:List (T⊕U)) (e:value v w=1) : Tiled v S w := by
    have flat : (w.map mk).flatMap Chunk.text=w := by
      clear e
      induction w with
      | nil => rfl
      | cons a w ih => change a :: (w.map mk).flatMap Chunk.text=a::w; rw [ih]
    have done := mixed H J normal v S alpha part both parse (w.map mk) (by rw [flat,e]; exact D.one_mem)
    rwa [flat] at done
  have vp (w:List (T⊕U)) : value v w=(read μ w).val := by
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (v a * ·) ih
  apply MullerSchupp.isVirtuallyFree_of_isContextFree (unionMarking H J m k)
  exact MullerSchupp.CheckedPathLanguages.isContextFree_congr (L:=fun w=>value v w=1)
    (fun w=>by rw [vp]; exact ⟨fun e=>Subtype.ext e,fun e=>congrArg Subtype.val e⟩) (to_cfl v 1 S closed)

/-- The factors are supplied only as finitely generated virtually free groups. -/
theorem virtually_free (H J : Subgroup G) [Finite (H⊓J:Subgroup G)] [Group.FG H] [Group.FG J]
    (normal:CyclicallyReducedInjects H J) (freeH:IsVirtuallyFree H) (freeJ:IsVirtuallyFree J) :
    IsVirtuallyFree (H⊔J:Subgroup G) := by
  obtain ⟨T,ev,⟨m⟩⟩ := WNPlane.fg_marking H
  obtain ⟨U,fv,⟨k⟩⟩ := WNPlane.fg_marking J
  exact marked_virtually_free H J normal (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize m) (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize k) freeH freeJ

#print axioms virtually_free
end WellNestedWordProblem.Geometry.AmalgamGrammar
