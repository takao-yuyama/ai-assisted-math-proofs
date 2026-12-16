import WNPlanePumpShape
import WNSparseContexts

/-! For each fixed ordered slice there is a finite set of possible
increment vectors. The same vector pumps along the entire ray. The
number of nonzero coordinates is bounded by twice the grammar width,
even when the projection fixes an arbitrarily long visible word. -/
namespace WellNestedWordProblem.SparsePalette
open WellNestedMCFG WNPlane.Contexts WellNestedWordProblem.SparseContexts
variable {T N B : Type} [LinearOrder T]

def delta {A : Type} [DecidableEq A] (x y : A) : Nat := if y=x then 1 else 0

private theorem counts {A : Type} [DecidableEq A] (x : A) (l : List A) :
    MCFG.value (delta x) l=l.count x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [MCFG.value_cons,ih,List.count_cons,delta,beq_iff_eq]
    split_ifs <;> omega

private theorem positive_delta {A : Type} [DecidableEq A] (x : A) (l : List A) :
    0<MCFG.value (delta x) l ↔ x∈l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases eq : a=x
    · subst a; simp [delta]
    · simp [delta,eq,Ne.symm eq,ih]

private theorem hole_occurs {G : Grammar T N} {c d : N} (O : Ctx G c d) {i : Nat} (hi : i<G.arity c) :
    Sum.inr i∈O.terms.flatten := by
  have v := O.conserved (delta i)
  have char_eq : vweight (T:=T) (delta i)=delta (Sum.inr i) := by
    funext s
    cases s <;> simp [vweight,delta]
  rw [size,char_eq] at v
  apply (positive_delta _ _).mp
  rw [v]
  exact (positive_delta _ _).mpr (List.mem_range.mpr hi)

theorem rows_sorted {G : Grammar T N} {c d : N} (O : Ctx G c d) (xs : Tuple T)
    (len : xs.length=G.arity c) (h : ∀ w∈plug O.terms xs, w.Pairwise (· ≤ ·)) :
    ∀ w∈xs, w.Pairwise (· ≤ ·) := by
  intro w hw
  obtain ⟨i,hi,at_i⟩ := List.getElem_of_mem hw
  obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp (hole_occurs O (len ▸ hi))
  obtain ⟨l,v,rfl⟩ := List.append_of_mem hit
  let exp := block (fun t => [t]) xs
  have eq : exp (Sum.inr i)=w := (List.getElem_eq_getD (l := xs) (i := i) (h := hi) []).symm.trans at_i
  have sort := h _ (show (l++Sum.inr i::v).flatMap exp ∈ plug O.terms xs from List.mem_map_of_mem hr)
  rw [List.flatMap_append,List.flatMap_cons,eq] at sort
  exact (List.pairwise_append.mp (List.pairwise_append.mp sort).2.1).1

private noncomputable def chosen {G : Grammar T N} (f : T→List B) (m : T→Nat) (a : N) (pat : Tuple Nat) :
    Ctx G a a := by
  classical exact if ex : ∃ F : Ctx G a a, shape F.terms=pat ∧ Quiet f F.terms ∧ 0<size (tweight m) F.terms
    then ex.choose else identity G a

omit [LinearOrder T] in
private theorem chosen_spec {G : Grammar T N} (f : T→List B) (m : T→Nat) (a : N) (pat : Tuple Nat)
    (ex : ∃ F : Ctx G a a, shape F.terms=pat ∧ Quiet f F.terms ∧ 0<size (tweight m) F.terms) :
    let F := chosen (G:=G) f m a pat
    shape F.terms=pat ∧ Quiet f F.terms ∧ 0<size (tweight m) F.terms := by
  classical simpa [chosen,ex] using ex.choose_spec

def vector {G : Grammar T N} {a : N} (F : Ctx G a a) (t : T) := size (tweight (delta t)) F.terms

noncomputable def palette [Fintype N] (G : Grammar T N) (f : T→List B) (m : T→Nat) : List (T→Nat) :=
  Finset.univ.toList.flatMap (fun a : N => (patterns (G.arity a)).map (fun p => vector (chosen (G:=G) f m a p)))

private theorem in_support {G : Grammar T N} {a : N} (F : Ctx G a a) (t : T) (pos : 0<vector F t) :
    Sum.inl t∈F.terms.flatten := by
  have op : tweight (delta t) = delta (Sum.inl t : T⊕Nat) := by
    funext s; cases s <;> simp [tweight,delta]
  unfold vector size at pos
  rw [op] at pos
  exact (positive_delta _ _).mp pos

private def iterate {G : Grammar T N} {a : N} (F : Ctx G a a) (xs : Tuple T) : Nat → Tuple T
  | 0 => xs
  | n+1 => plug F.terms (iterate F xs n)

theorem sparse_pumping [Fintype B] [Fintype N] [Finite T] (G : Grammar T N) (wn : G.WellNested)
    (k : Nat) (width : ∀ a, G.arity a≤k) (sort : ∀ w∈G.language, w.Pairwise (· ≤ ·))
    (f : T→List B) (m : T→Nat) (L : Nat) (w : List T) (d : w∈G.language)
    (visible : (w.flatMap f).length ≤ L)
    (large : (base G m)^((colors (B:=B) G L).length+1)<MCFG.value m w) :
    ∃ e ∈ palette G f m, (∃ E : Finset T, E.card≤2*k ∧ ∀ t, 0<e t → t∈E) ∧
      ∃ h>0, ∀ n : Nat, ∃ v ∈ G.language, v.flatMap f=w.flatMap f ∧
        MCFG.value m v=MCFG.value m w+n*h ∧ ∀ t, v.count t=w.count t+n*e t := by
  classical
  have der : G.Derives G.start [w] := d
  obtain ⟨a,xs,F,hx,fix_,lt⟩ := repetition G wn f m (s := (G.start,[w])) der L
    (by simpa [color,mapWords] using visible) (by simpa [size] using large)
  obtain ⟨dx,O,out⟩ := hx
  change plug O.terms xs=[w] at out
  have quiet := quiet_of_fixed F f xs dx.arity fix_
  change size m xs < size m (plug F.terms xs) at lt
  have plus : 0<size (tweight m) F.terms := by
    have le : size m xs < size (tweight m) F.terms + size m xs :=
      lt.trans_eq (plug_size F m xs dx.arity)
    omega
  let P := chosen (G:=G) f m a (shape F.terms)
  obtain ⟨pattern,sil,positive⟩ := chosen_spec f m a _ ⟨F,rfl,quiet,plus⟩
  change shape P.terms=shape F.terms at pattern
  change Quiet f P.terms at sil
  change 0<size (tweight m) P.terms at positive
  let xs' := iterate P xs
  have ok (n : Nat) : G.Derives a (xs' n) := by
    induction n with
    | zero => exact dx
    | succ n ih => exact P.generate _ ih
  have root (n : Nat) : ∃ v ∈ G.language, plug O.terms (xs' n)=[v] := by
    have dd := O.generate _ (ok n)
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (dd.arity.trans G.start_arity)
    exact ⟨v,by change G.Derives G.start [v]; rw [←hv]; exact dd,hv⟩
  have sorted (n : Nat) : ∀ v∈xs' n, v.Pairwise (· ≤ ·) := by
    apply rows_sorted O _ (ok n).arity
    obtain ⟨v,hv,eq⟩ := root n
    rw [eq]
    simpa using sort v hv
  obtain ⟨E,hE,cover⟩ := pump_support P xs' (fun n => (ok n).arity) (fun _ => rfl) sorted
  have derived (n : Nat) : mapWords f (xs' n)=mapWords f xs := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change mapWords f (plug P.terms (xs' n))=_
      rw [visible_action,ih,quiet_action sil,pattern,←quiet_action quiet,←visible_action,fix_]
  have grows (n : Nat) (z : T→Nat) :
      size z (xs' n)=size z xs + n*size (tweight z) P.terms := by
    induction n with
    | zero => simp [xs',iterate]
    | succ n ih =>
      change size z (plug P.terms (xs' n))=_
      rw [plug_size P _ _ (ok n).arity,ih,Nat.succ_mul]; omega
  refine ⟨vector P,List.mem_flatMap.mpr ⟨a,by simp,List.mem_map.mpr ⟨_,shape_mem F,rfl⟩⟩,
    ⟨E,hE.trans (Nat.mul_le_mul_left _ (width a)),fun t ht => cover _ (in_support P t ht)⟩,
    size (tweight m) P.terms,positive,fun n => ?_⟩
  obtain ⟨v,hv,eq⟩ := root n
  have projected := congrArg (mapWords f) eq
  have initial := congrArg (mapWords f) out
  rw [visible_action,derived] at projected
  rw [visible_action] at initial
  have mass (z : T→Nat) : MCFG.value z v = MCFG.value z w+n*size (tweight z) P.terms := by
    have old := congrArg (size z) out
    have new := congrArg (size z) eq
    rw [plug_size O _ _ dx.arity] at old
    rw [plug_size O _ _ (ok n).arity,grows] at new
    simp only [size,List.flatten_cons,List.flatten_nil,List.append_nil] at old new
    unfold size
    omega
  exact ⟨v,hv,by simpa [mapWords] using projected.symm.trans initial,mass m,
    fun t => by simpa only [counts,vector] using mass (delta t)⟩

#print axioms sparse_pumping
end WellNestedWordProblem.SparsePalette
