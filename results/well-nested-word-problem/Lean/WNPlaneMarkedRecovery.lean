import WNPlaneMarkedSlices

/-! Every conjugator of a positive power is recovered by an actual
outside branch and a red derivation for one of the fixed grammar keys.
The first visible word stays unchanged at every iterate of that key. -/
namespace WNPlane.MarkedRepetition
open WellNestedMCFG Contexts PowerCoding WellNestedWordProblem.OrderedBranch
open WellNestedWordProblem.OrderedBranch.Pumping (Witness Key chosen Good)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {T N G:Type} [Group G]

theorem recover {ev:T→G} (m:Marking ev) {a b g:G} (powEq:∃p:ℕ,0<p ∧ a^p=MulAut.conj g (b^p))
    {Γ:Grammar (Token T) N} [Fintype N] (wn:Γ.WellNested) (lang:Γ.language=LanguageOf ev a b) :
    ∃(key:Key Γ) (I:Witness Γ key.1 key.1) (O:Tuple (Token T⊕ℕ)) (r:Tuple (Token T)) (u v:List T),
      chosen Γ visible weight key=some I ∧ Good Γ visible weight key I ∧
      Branch Γ key.1 O ∧ Γ.Derives key.1 r ∧ read ev u=g ∧
      ∀k:ℕ,(full O I r k).flatMap visible=u.map Sum.inl++v.map Sum.inr := by
  classical
  let _ := finite_of_list m.letters m.all
  let _ := Fintype.ofFinite T
  obtain ⟨p,hp,e⟩ := powEq
  obtain ⟨u,hu⟩ := m.generates g
  obtain ⟨v,hv⟩ := m.generates g⁻¹
  let L := u.length+v.length
  let K := (base Γ weight)^((colors (B:=T⊕T) Γ L).length+1)
  let n := p*(K+1)
  let w := encode n u n v
  have eq : a^n=MulAut.conj g (b^n) := by
    simp only [n,pow_mul,map_pow] at *; rw [e]
  have gen : w∈Γ.language := by
    rw [lang]; refine ⟨?_,sorted ..⟩
    rw [eval_encode,hu,hv,eq]
    change (g*b^n*g⁻¹)⁻¹*g*b^n*g⁻¹=1
    group
  have heavy : K<n := by
    have bound := Nat.mul_le_mul_right (K+1) hp
    change K+1≤p*(K+1)
    simpa only [Nat.one_mul] using bound
  have sz : K<size weight [w] := by simpa [size,w,weight_encode] using heavy
  have len : (color visible (Γ.start,[w])).2.flatten.length≤L := by simp [color,mapWords,w,L,visible_encode]
  obtain ⟨key,r,O,I,selected,good,dr,outer,fix⟩ := WellNestedWordProblem.OrderedBranch.Pumping.uniform Γ wn visible weight
    (s:=(Γ.start,[w])) gen L len sz
  obtain ⟨Q,br,rep⟩ := O.follow (root _) .start
  have real : render Q r=w := by
    rw [rep r dr.arity,outer]
    simp [render,root,Γ.start_arity,block]
  refine ⟨key,I,Q,r,u,v,selected,good,br,dr,hu,fun k => ?_⟩
  have e0 := congrArg (List.flatMap visible) real
  rw [render_visible] at e0
  rw [full,render_visible,original_visible I visible r dr.arity fix k,e0,visible_encode]

#print axioms recover
end WNPlane.MarkedRepetition
