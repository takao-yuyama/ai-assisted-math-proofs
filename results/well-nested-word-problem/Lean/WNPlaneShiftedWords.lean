import WNPlaneEvaluationAction
import WNPlaneGenericLabels
import WNEndpointFactorTransport

/-! Spell a transported free-product element syllable by syllable.
A transported factor carries an oriented label, and agreement on that
single label forces agreement on the entire factor. -/
namespace WNPlane.EvaluationProduct
open WellNestedWordProblem.EndpointFreeProduct VirtualCentralizer Monoid.CoprodI
attribute [local instance] WNPlane.projectInstance
variable {F G I:Type} [Group F] [Group G]

abbrev Key (A:Axes.System G) (f:I→F→*G) := Moving f⊕A.Dir

def rawKey (A:Axes.System G) (f:I→F→*G) (k:Key A f) (sg:Bool) : Raw A f :=
  k.elim Sum.inl (fun d => .inr (d,sg))

noncomputable def shiftedKey (A:Axes.System G) (f:I→F→*G) (c:G) : Key A f→Key A f :=
  Sum.map (moveMap c) (shiftAxis A c)

noncomputable def shiftedLetter (A:Axes.System G) (f:I→F→*G) (c:G) (s:Letter F (Moving f) A.Dir) :
    Letter F (Moving f) A.Dir :=
  match s with
  | ⟨.inl g,q⟩ => ⟨.inl (moveMap c g),q⟩
  | ⟨.inr d,q⟩ => ⟨.inr (shiftAxis A c d),orientation A c d q⟩

theorem shifted_key (A:Axes.System G) (f:I→F→*G) (c:G) (s:Letter F (Moving f) A.Dir) :
    (shiftedLetter A f c s).1=shiftedKey A f c s.1 := by
  obtain ⟨k,q⟩ := s; cases k <;> rfl

theorem shifted_of (A:Axes.System G) (f:I→F→*G) (c:G) (s:Letter F (Moving f) A.Dir) :
    of (M:=Factor F) (i:=(shiftedLetter A f c s).1) (shiftedLetter A f c s).2=translate A f c (of s.2) := by
  obtain ⟨k,q⟩ := s; cases k <;> simp [translate,sendLetter,shiftedLetter] <;> rfl

theorem shifted_spelling (A:Axes.System G) (f:I→F→*G) (c:G) (w:List (Letter F (Moving f) A.Dir)) :
    spelling (w.map (shiftedLetter A f c))=translate A f c (spelling w) := by
  simp only [spelling,List.map_map,map_list_prod]
  apply congrArg List.prod; apply List.map_congr_left
  exact fun s _ => shifted_of A f c s

theorem signed_key (A:Axes.System G) (f:I→F→*G) (c:G) (k:Key A f) :
    ∃sg:Bool,carry c (rawValue A f (rawKey A f k sg))=rawValue A f (rawKey A f (shiftedKey A f c k) false) := by
  cases k with
  | inl g => exact ⟨false,rfl⟩
  | inr d =>
    rcases Classical.choose_spec (A.transport c d) with pos|neg
    · exact ⟨false,congrArg Sum.inr pos⟩
    · refine ⟨true,congrArg Sum.inr ?_⟩
      change Axes.push c (A.axis d)⁻¹=A.axis (shiftAxis A c d)
      rw [show Axes.push c (A.axis d)⁻¹=(Axes.push c (A.axis d))⁻¹ from map_inv _ _,neg,inv_inv]
      rfl

theorem match_factor (A:Axes.System G) (f:I→F→*G) (inj:Function.Injective (allEv A f))
    (c b:G) (k:Key A f) (match_:carry c (rawValue A f (rawKey A f k false))=carry b (rawValue A f (rawKey A f k false))) :
    (translate A f c).comp (of (i:=k))=(translate A f b).comp (of (i:=k)) := by
  apply MonoidHom.ext
  intro q
  apply inj
  funext x
  change Ev A f x (translate A f c (of q))=Ev A f x (translate A f b (of q))
  rw [translate_eval,translate_eval]
  change Axes.push c (Ev A f x (of q))=Axes.push b (Ev A f x (of q))
  cases k with
  | inl g =>
    have e := DFunLike.congr_fun (Sum.inl.inj match_) x
    have at_ : Ev A f x (of (i:=(.inl g:Key A f)) q)=(g.val x)^q.toAdd := by simp [Ev,evaluate,evaluateLetter]
    rw [at_]
    change MulAut.conj c _=MulAut.conj b _
    rw [map_zpow,map_zpow]
    exact congrArg (fun z:G => z^q.toAdd) e
  | inr d =>
    have e : Axes.push c (A.axis d)=Axes.push b (A.axis d) := Sum.inr.inj match_
    have at_ : Ev A f x (of (i:=(.inr d:Key A f)) q)=(A.axis d)^(q x).toAdd := by simp [Ev,evaluate,evaluateLetter]
    rw [at_]
    change MulAut.conj c _=MulAut.conj b _
    rw [map_zpow,map_zpow]
    exact congrArg (fun z:G => z^(q x).toAdd) e

#print axioms match_factor
end WNPlane.EvaluationProduct
