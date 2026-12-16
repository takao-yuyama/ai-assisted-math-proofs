import WNPlaneMarkedRows
import WNPlaneSyllableDifferences
import WNPlaneMarkedRecovery

/-! Finite geometric types for the two cuts. An accepted type records
ordinary terminal words in red and circular blue coordinates, together
with their cyclic order and the commensurator law on all derivations. -/
namespace WNPlane.MarkedTemplate
open WellNestedMCFG Contexts PowerCoding MarkedRepetition WellNestedWordProblem.OrderedBranch Circular TwoRows
open WellNestedWordProblem.OrderedBranch.Pumping (Witness Key chosen Good)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {G T N:Type} [Group G]

structure Format (N T:Type) where
  head : N
  u : List (Atom T)
  v : List (Atom T)

def atWord (w:List (Atom T)) (b r:Tuple T) := w.flatMap (readAt r b)

def Valid {Γ:Grammar (Token T) N} (ev:T→G) (a b:G) (f:Format N (Token T)) : Prop :=
  ∀O:Tuple (Token T⊕ℕ),Branch Γ f.head O →
    (two (Circular.exterior O) f.u f.v).Ordered (Γ.arity f.head) ∧ ∀r:Tuple (Token T),Γ.Derives f.head r →
      read (evalTok ev a b) (atWord f.u (Circular.exterior O) r)∈ShortCoset.commensuratorSubgroup a ∧
      read (evalTok ev a b) (atWord f.u (Circular.exterior O) r)*read (evalTok ev a b) (atWord f.v (Circular.exterior O) r)=1

theorem own (a:G) : a∈ShortCoset.commensuratorSubgroup a := by
  change MullerSchupp.ParentCosets.Related a (a*a*a⁻¹)
  rw [mul_inv_cancel_right]; exact MullerSchupp.ParentCosets.related_refl a

def options (n:N) (w:List (Atom T)) := (List.range (w.length+1)).flatMap fun j =>
  (List.range (w.length+1)).map fun i => Format.mk n ((w.rotate j).take i) ((w.rotate j).drop i)

theorem in_options (n:N) (w u v:List (Atom T)) (rot:List.IsRotated (u++v) w) :
    Format.mk n u v∈options n w := by
  obtain ⟨j,hj,eq⟩ := List.isRotated_iff_mod.mp rot.symm
  have len := rot.perm.length_eq
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨u.length,List.mem_range.mpr (by simp only [List.length_append] at len; omega),?_⟩⟩
  rw [eq]; simp

structure Pair {Γ:Grammar (Token T) N} {n:N} (I:Witness Γ n n) where
  small : ℕ
  big : ℕ
  lt : small<big
  equal : ∀r:Tuple (Token T),mapWords visible (plug (iter I small).terms r)=mapWords visible (plug (iter I big).terms r)

noncomputable def pair {Γ:Grammar (Token T) N} {n:N} (I:Witness Γ n n) (q:Quiet visible I.terms) : Pair I := by
  choose j hj using (show ∃j,∃k:ℕ,j<k ∧ ∀r:Tuple (Token T),
    mapWords visible (plug (iter I j).terms r)=mapWords visible (plug (iter I k).terms r) from stable I visible q)
  exact ⟨j,hj.choose,hj.choose_spec.1,hj.choose_spec.2⟩

theorem build_type {ev:T→G} {a b:G} (sign:b=a ∨ b=a⁻¹) (inf:InfiniteOrder a)
    {Γ:Grammar (Token T) N} (wn:Γ.WellNested) (lang:Γ.language=LanguageOf ev a b) {n:N} (I:Witness Γ n n)
    (pos:0<size (tweight weight) I.terms) (P:Pair I) {O} (br:Branch Γ n O)
    {r:Tuple (Token T)} (der:Γ.Derives n r) {u v:List T}
    (visibleWord:(full O I r P.big).flatMap visible=u.map Sum.inl++v.map Sum.inr) :
    ∃f∈options n (cycle (iter I P.big).terms (List.range (Γ.arity n))),Valid (Γ:=Γ) ev a b f ∧
      ∃i j:ℕ,f.head=n ∧ read (evalTok ev a b) (atWord f.u (Circular.exterior O) r)=(a⁻¹)^i*read ev u*b^j := by
  let J := iter I P.big
  let ids := List.range (Γ.arity n)
  let s := skeleton J.terms ids
  have plus := compared_inputs sign inf wn lang I pos P.lt P.equal br der
  have hx : lit X∈s := by
    rw [show s=skeleton J.terms (List.range J.terms.length) from by rw [J.length]]
    apply pin_mem PowerCoding.weight X (by intro t; cases t with | inl opt => cases opt <;> simp [PowerCoding.weight,X] | inr opt => simp [PowerCoding.weight])
    rw [charge]; exact Nat.mul_pos (by have := P.lt; omega) pos
  have hy : lit Y∈s := by
    rw [show s=skeleton J.terms (List.range J.terms.length) from by rw [J.length]]
    apply pin_mem yw Y (by intro t; cases t with | inl opt => simp [yw] | inr opt => cases opt <;> simp [yw,Y])
    rw [charge]; exact Nat.mul_pos (by have := P.lt; omega) plus.1
  obtain ⟨pre,post,covers⟩ := word wn br J.terms r
  have recognized : full O I r P.big∈LanguageOf ev a b := lang ▸ accepts br _ (J.generate _ der)
  obtain ⟨l,mid,t,cut⟩ := split_pins s hx hy pre post r (Circular.exterior O) (covers ▸ recognized.2)
  obtain ⟨z,last⟩ := cycle_end J.terms ids (by have := Γ.arity_pos n; simp [ids,ne_of_gt this])
  let U := lit X::mid
  let V := (lit Y::(t++[Sum.inr z]))++l
  let rest := lit Y::(t++[Sum.inr z])
  have canon : cycle J.terms ids=l++(U++rest) := by
    rw [last,show skeleton J.terms ids=s from rfl,cut]
    simp only [rest,U,List.append_assoc,List.cons_append]
  have rot : List.IsRotated (U++V) (cycle J.terms ids) := by
    rw [canon,show U++V=(U++rest)++l from (List.append_assoc U rest l).symm]
    exact List.isRotated_append
  let e := evalTok ev a b
  let E := ShortCoset.commensuratorSubgroup a
  have we (w) (h:w∈Γ.language) : (w.map e).prod=1 := by
    have ok : w∈LanguageOf ev a b := lang ▸ h
    exact (ShortCoset.read_eval e w).symm.trans ok.1
  have form {O'} (other:Branch Γ n O') {r'} (red:Γ.Derives n r') :
      ∃p w q v',full O' I r' P.big=encode p w q v' ∧ read ev w∈E ∧
        ∃i j:ℕ,read e (atWord U (Circular.exterior O') r')=(a⁻¹)^i*read ev w*b^j := by
    obtain ⟨p,w,q,v',eq,mem⟩ := (compared_inputs sign inf wn lang I pos P.lt P.equal other red).2
    obtain ⟨pre,post,split⟩ := realization wn other J.terms r' l mid t cut
    obtain ⟨i,j,h⟩ := read_segment ev a b p w q v' pre _ post (eq.symm.trans split)
    exact ⟨p,w,q,v',eq,mem,i,j,h⟩
  refine ⟨⟨n,U,V⟩,in_options n _ _ _ rot,?_,?_⟩
  · intro O' other
    refine ⟨fixed_order J _ _ _ rot,?_⟩
    intro r' red
    obtain ⟨_,_,_,_,_,mem,i,j,eq⟩ := form other red
    have ha : a∈E := own a
    have hb : b∈E := sign.elim (fun h => h ▸ ha) (fun h => h ▸ E.inv_mem ha)
    constructor
    · rw [eq]; exact E.mul_mem (E.mul_mem (E.pow_mem (E.inv_mem ha) i) mem) (E.pow_mem hb j)
    · rw [ShortCoset.read_eval,ShortCoset.read_eval]
      exact cycle_unit wn e we J other r' red U V rot
  · obtain ⟨_,w,_,v',eq,_,i,j,h⟩ := form br der
    rw [eq,visible_encode] at visibleWord
    obtain ⟨rfl,_⟩ := vis_inj visibleWord
    exact ⟨i,j,rfl,h⟩

#print axioms build_type
end WNPlane.MarkedTemplate
