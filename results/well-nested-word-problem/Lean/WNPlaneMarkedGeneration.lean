import WNPlaneMarkedFamilies

/-! A finite set of marked coefficient pairs recovers all conjugators of
positive powers, and all their unrestricted red and blue substitutions
remain inside the same commensurator. -/
namespace WNPlane.MarkedTemplate
open WellNestedMCFG Contexts PowerCoding MarkedRepetition WellNestedWordProblem.OrderedBranch Circular
open WellNestedWordProblem.OrderedBranch.Pumping (Witness Key chosen Good)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {G T N:Type} [Group G]

noncomputable def table (Γ:Grammar (Token T) N) (key:Key Γ) : List (Format N (Token T)) := by
  classical
  exact if h:∃I,chosen Γ visible weight key=some I ∧ Good Γ visible weight key I then
    let I := h.choose
    let p := pair I h.choose_spec.2.2.1
    options key.1 (cycle (iter I p.big).terms (List.range (Γ.arity key.1)))
  else []

theorem table_eq {Γ:Grammar (Token T) N} (key:Key Γ) (I:Witness Γ key.1 key.1)
    (e:chosen Γ visible weight key=some I) (good:Good Γ visible weight key I) :
    table Γ key=options key.1 (cycle (iter I (pair I good.2.1).big).terms (List.range (Γ.arity key.1))) := by
  classical
  let h : ∃I,chosen Γ visible weight key=some I ∧ Good Γ visible weight key I := ⟨I,e,good⟩
  unfold table; rw [dite_eq_left h]
  have id : h.choose=I := Option.some.inj (h.choose_spec.1.symm.trans e)
  have same (x y:Witness Γ key.1 key.1) (qx:Quiet visible x.terms) (qy:Quiet visible y.terms) (eq:x=y) :
      options key.1 (cycle (iter x (pair x qx).big).terms (List.range (Γ.arity key.1)))=
      options key.1 (cycle (iter y (pair y qy).big).terms (List.range (Γ.arity key.1))) := by subst y; rfl
  exact same _ _ _ _ id

structure System (ev:T→G) (a b:G) where
  count : ℕ
  gram : Grammar (Token T) (Fin (count+1))
  nested : gram.WellNested
  language : gram.language=LanguageOf ev a b
  forms : Set (Format (Fin (count+1)) (Token T))
  finite_forms : forms.Finite
  valid : ∀f∈forms,Valid (Γ:=gram) ev a b f
  live : ∀f∈forms,∃O,Branch gram f.head O

def System.values {ev:T→G} {a b:G} (S:System ev a b) : Set G :=
  {g | ∃f∈S.forms,∃O:Tuple (Token T⊕ℕ),Branch S.gram f.head O ∧ ∃r:Tuple (Token T),S.gram.Derives f.head r ∧
    read (evalTok ev a b) (atWord f.u (Circular.exterior O) r)=g}

theorem System.inside {ev:T→G} {a b:G} (S:System ev a b) : S.values⊆ShortCoset.commensuratorSubgroup a := by
  rintro _ ⟨f,hf,O,br,r,der,rfl⟩
  exact ((S.valid f hf O br).2 r der).1

theorem systems {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (a b:G)
    (sign:b=a ∨ b=a⁻¹) (inf:InfiniteOrder a) :
    ∃S:System ev a b,∀g:G,(∃p:ℕ,0<p ∧ a^p=MulAut.conj g (b^p)) →
      ∃i j:ℕ,(a⁻¹)^i*g*b^j∈S.values := by
  classical
  obtain ⟨n,Γ,wn,lang⟩ := language_wn m wp a b
  let all : List (Format (Fin (n+1)) (Token T)) := (Finset.univ.toList:List (Key Γ)).flatMap (table Γ)
  let D := {f | f∈all ∧ Valid (Γ:=Γ) ev a b f ∧ ∃O,Branch Γ f.head O}
  let S:System ev a b := ⟨n,Γ,wn,lang,D,all.finite_toSet.subset (fun _ h => h.1),fun _ h => h.2.1,fun _ h => h.2.2⟩
  refine ⟨S,fun g powEq => ?_⟩
  obtain ⟨key,I,O,r,u,v,sel,good,br,der,hu,real⟩ := recover m powEq wn lang
  let P := pair I good.2.1
  obtain ⟨f,hf,valid,i,j,eh,val⟩ := build_type sign inf wn lang I good.2.2 P br der (real P.big)
  have part : f∈table Γ key := by rw [table_eq key I sel good]; exact hf
  have mem : f∈S.forms := ⟨List.mem_flatMap.mpr ⟨key,by simp,part⟩,valid,O,eh ▸ br⟩
  refine ⟨i,j,f,mem,O,eh ▸ br,r,eh ▸ der,?_⟩
  rw [val,hu]

theorem generator_systems {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (a:G)
    (inf:InfiniteOrder a) : ∃(P:System ev a a) (Q:System ev a a⁻¹),
      Subgroup.closure (insert a (P.values∪Q.values))=ShortCoset.commensuratorSubgroup a := by
  obtain ⟨P,keep⟩ := systems m wp a a (Or.inl rfl) inf
  obtain ⟨Q,flip⟩ := systems m wp a a⁻¹ (Or.inr rfl) inf
  let K := Subgroup.closure (insert a (P.values∪Q.values))
  have ha : a∈K := Subgroup.subset_closure (Set.mem_insert _ _)
  have recoverG (b g:G) (hb:b∈K) {i j:ℕ} (e:(a⁻¹)^i*g*b^j∈K) : g∈K := by
    have z := K.mul_mem (K.mul_mem (K.inv_mem (K.pow_mem (K.inv_mem ha) i)) e) (K.inv_mem (K.pow_mem hb j))
    simpa [mul_assoc] using z
  refine ⟨P,Q,le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
  · intro g hg; rcases hg with rfl|h
    · exact own _
    · exact h.elim (fun z => P.inside z) (fun z => Q.inside z)
  · intro g hg
    obtain ⟨p,q,hp,_,sgn⟩ := hg
    obtain rfl := balanced m wp a inf sgn
    rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project] at sgn
    rcases sgn with eq|eq
    · obtain ⟨i,j,mem⟩ := keep g ⟨p,hp,eq⟩
      exact recoverG a g ha (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Or.inl mem)))
    · have e : a^p=MulAut.conj g ((a⁻¹)^p) := by rw [inv_pow,map_inv]; exact eq
      obtain ⟨i,j,mem⟩ := flip g ⟨p,hp,e⟩
      exact recoverG a⁻¹ g (K.inv_mem ha) (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Or.inr mem)))

#print axioms generator_systems
end WNPlane.MarkedTemplate
