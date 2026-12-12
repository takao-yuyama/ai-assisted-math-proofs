import NilpotentRegister.Main
import Mathlib.Computability.PartrecCode
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Submonoid.Membership

/-! Effective word problems and the enumeration of accepting runs. -/

namespace NilpotentRegister

open Primrec

/-- The words over a specified alphabet that evaluate to the identity. -/
def wordProblem {A G : Type*} [Group G] (f : A → G) : Language A :=
  {w | (w.map f).prod = 1}

private theorem rePred_exists_of_primrec {A B : Type*} [Primcodable A] [Primcodable B]
    {check : A → B → Bool} (hc : Primrec₂ check) :
    REPred fun a => ∃ b, check a b = true := by
  let search (a : A) (n : ℕ) : Option Unit :=
    bif (Encodable.decode (α := B) n).elim false (check a) then some () else none
  have hs : Primrec₂ search := by
    refine (Primrec.cond
      (option_casesOn (Primrec.decode.comp snd) (const false)
        (hc.comp (fst.comp fst) snd).to₂) (const (some ())) (const none)).to₂.of_eq ?_
    intro a n
    unfold search
    cases Encodable.decode (α := B) n <;> rfl
  refine (Partrec.rfindOpt hs.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, u, hu⟩
    cases hd : Encodable.decode (α := B) n with
    | none => simp [search, hd] at hu
    | some b =>
      cases h : check a b with
      | false => simp [search, hd, h] at hu
      | true => exact ⟨b, h⟩
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, (), by simp [search, hb]⟩

private theorem exists_primrec_witness {A : Type*} [Primcodable A]
    {p : A → Prop} (hp : REPred p) :
    ∃ check : A → ℕ → Bool, Primrec₂ check ∧ ∀ a, p a ↔ ∃ n, check a n = true := by
  let f (a : A) : Part Unit := Part.assert (p a) fun _ => Part.some ()
  have he := Nat.Partrec.Code.exists_code.mp (show Partrec f from hp)
  obtain ⟨c, hc⟩ := he
  refine ⟨fun a n => (c.evaln n (Encodable.encode a)).isSome, ?_, fun a => ?_⟩
  · exact (option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((snd.pair (const c)).pair (Primrec.encode.comp fst)))).to₂
  · have hdom : (c.eval (Encodable.encode a)).Dom ↔ p a := by
      rw [hc]
      simp [f, Part.dom_iff_mem]
    rw [← hdom]
    simp only [Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists,
      Option.mem_def]
    exact exists_comm

/-- Enumerating finite paths preserves recursive enumerability of register equality. -/
theorem BlindGroupAutomaton.rePred_mem_accepts_of_rePred_wordProblem
    {A G : Type} [Group G] [Primcodable A] (m : BlindGroupAutomaton A G)
    [Primcodable m.Edge] (h : REPred fun l => l ∈ wordProblem (fun e => (m.label e).2)) :
    REPred fun w => w ∈ m.accepts := by
  classical
  let _ : Fintype m.State := m.finiteState
  let _ : Fintype m.Edge := m.finiteEdge
  let _ : Primcodable m.State :=
    Primcodable.ofEquiv (Fin (Fintype.card m.State)) (Fintype.equivFin _)
  let control (l : List m.Edge) := (l.foldl m.advance (some m.start)).elim false m.final
  have hc : Primrec control :=
    (Primrec.dom_finite (fun q : Option m.State => q.elim false m.final)).comp
      (list_foldl Primrec.id (const (some m.start))
        ((Primrec.dom_finite (fun p : Option m.State × m.Edge => m.advance p.1 p.2)).comp snd).to₂)
  have hw : Primrec m.inputWord :=
    listFilterMap Primrec.id ((Primrec.dom_finite (fun e => (m.label e).1)).comp snd).to₂
  obtain ⟨check, hcheck, hcheck_spec⟩ := exists_primrec_witness h
  let accepts (w : List A) (s : List m.Edge × ℕ) : Bool :=
    (control s.1 && (m.inputWord s.1 == w)) && check s.1 s.2
  have hand : Primrec₂ (· && ·) := Primrec.dom_finite _
  have hacc : Primrec₂ accepts := by
    refine (hand.comp (hand.comp (hc.comp (fst.comp snd))
      (Primrec.beq.comp (hw.comp (fst.comp snd)) fst)) (hcheck.comp (fst.comp snd)
        (snd.comp snd))).to₂.of_eq ?_
    intro w s
    rw [Bool.eq_iff_iff]
    simp [accepts, beq_iff_eq]
  refine (rePred_exists_of_primrec hacc).of_eq fun w => ?_
  rw [BlindGroupAutomaton.mem_accepts_iff]
  simp only [accepts, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨l, k⟩, ⟨hq, hw⟩, hk⟩
    exact ⟨l, hq, hw, (hcheck_spec l).mpr ⟨k, hk⟩⟩
  · rintro ⟨l, hq, hw, hl⟩
    obtain ⟨k, hk⟩ := (hcheck_spec l).mp hl
    exact ⟨(l, k), ⟨hq, hw⟩, hk⟩

/-- A group word problem restricted to a finite list of register values is RE. -/
def HasREWordProblem (G : Type) [Group G] : Prop :=
  ∀ {A : Type} [Finite A] [Primcodable A] (f : A → G),
    REPred fun w => w ∈ wordProblem f

theorem BlindGroupAutomaton.isRecursivelyEnumerable_accepts_of_hasREWordProblem
    {A G : Type} [Group G] [Finite A] (m : BlindGroupAutomaton A G)
    (h : HasREWordProblem G) : m.accepts.IsRecursivelyEnumerable := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Primcodable A := Primcodable.ofEquiv (Fin (Fintype.card A)) (Fintype.equivFin A)
  let _ : Fintype m.Edge := m.finiteEdge
  let _ : Primcodable m.Edge := Primcodable.ofEquiv (Fin (Fintype.card m.Edge)) (Fintype.equivFin _)
  exact m.rePred_mem_accepts_of_rePred_wordProblem (h _)

section FreeWords

variable {A : Type} [Primcodable A] [DecidableEq A]

private theorem primrec_reduce : Primrec (@FreeGroup.reduce A _) := by
  let combine (x : A × Bool) (l : List (A × Bool)) : List (A × Bool) :=
    l.casesOn [x] fun y ys => bif (x.1 == y.1) && ! (x.2 == y.2) then ys else x :: y :: ys
  have hsingle : Primrec (fun x : A × Bool => [x]) :=
    list_cons.comp Primrec.id (const [])
  have htest : Primrec (fun p : (A × Bool) × (A × Bool) =>
      (p.1.1 == p.2.1) && !(p.1.2 == p.2.2)) :=
    (Primrec.dom_finite (fun p : Bool × Bool => p.1 && p.2)).comp
      ((Primrec.beq.comp (fst.comp fst) (fst.comp snd)).pair
        (Primrec.not.comp (Primrec.beq.comp (snd.comp fst) (snd.comp snd))))
  have hstep : Primrec (fun p : (A × Bool) × ((A × Bool) × List (A × Bool)) =>
      bif (p.1.1 == p.2.1.1) && !(p.1.2 == p.2.1.2) then p.2.2 else p.1 :: p.2.1 :: p.2.2) :=
    Primrec.cond (htest.comp (fst.pair (fst.comp snd))) (snd.comp snd)
      (list_cons.comp fst (list_cons.comp (fst.comp snd) (snd.comp snd)))
  have hc : Primrec₂ combine := by
    refine (list_casesOn snd (hsingle.comp fst)
      (hstep.comp ((fst.comp fst).pair snd)).to₂).to₂.of_eq ?_
    intro x l
    cases l <;> rfl
  refine (list_foldr Primrec.id (const []) (hc.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro w
  change List.foldr combine [] w = FreeGroup.reduce w
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldr_cons, ih, FreeGroup.reduce.cons]
    unfold combine
    cases FreeGroup.reduce w with
    | nil => rfl
    | cons y ys =>
      obtain ⟨x, b⟩ := x
      obtain ⟨y, c⟩ := y
      cases b <;> cases c <;> by_cases h : x = y <;> simp [h, beq_iff_eq]

private abbrev ReducedWord (A : Type) [DecidableEq A] :=
  {w : List (A × Bool) // FreeGroup.reduce w = w}

private def reducedWordEquiv : FreeGroup A ≃ ReducedWord A where
  toFun x := ⟨x.toWord, FreeGroup.reduce_toWord x⟩
  invFun w := FreeGroup.mk w.val
  left_inv _ := FreeGroup.mk_toWord
  right_inv w := Subtype.ext w.property

private theorem primrec_reducedWord : PrimrecPred (fun w : List (A × Bool) =>
    FreeGroup.reduce w = w) :=
  Primrec.eq.comp primrec_reduce Primrec.id

private local instance : Primcodable (ReducedWord A) := Primcodable.subtype primrec_reducedWord

private local instance : Primcodable (FreeGroup A) := Primcodable.ofEquiv _ reducedWordEquiv

private theorem primrec_toWord : Primrec (FreeGroup.toWord : FreeGroup A → List (A × Bool)) :=
  (Primrec.subtype_val (hp := primrec_reducedWord)).comp
    (Primrec.of_equiv (e := reducedWordEquiv))

private theorem primrec_mk : Primrec (@FreeGroup.mk A) := by
  apply (Primrec.of_equiv_iff reducedWordEquiv).mp
  exact (Primrec.subtype_val_iff (hp := primrec_reducedWord)).mp primrec_reduce

private theorem primrec_free_mul : Primrec₂ (· * · : FreeGroup A → FreeGroup A → FreeGroup A) := by
  refine (primrec_mk.comp (list_append.comp (primrec_toWord.comp fst)
    (primrec_toWord.comp snd))).of_eq ?_
  intro ⟨a, b⟩
  simp [← FreeGroup.mul_mk, FreeGroup.mk_toWord]

private theorem primrec_free_inv : Primrec (Inv.inv : FreeGroup A → FreeGroup A) := by
  have hrev : Primrec (@FreeGroup.invRev A) := by
    apply Primrec.of_eq (list_map (list_reverse (α := A × Bool)) ((fst.pair (Primrec.not.comp snd)).comp snd).to₂)
    intro w
    simp [FreeGroup.invRev]
  exact (primrec_mk.comp (hrev.comp primrec_toWord)).of_eq fun a => by
    rw [← FreeGroup.inv_mk, FreeGroup.mk_toWord]

private theorem primrec_prod_map_free {B : Type*} [Primcodable B] {f : B → FreeGroup A}
    (hf : Primrec f) : Primrec (fun w : List B => (w.map f).prod) := by
  refine (list_foldr Primrec.id (const 1)
    (primrec_free_mul.comp (hf.comp (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro w
  induction w <;> simp_all

/-- Free reduction gives a primitive recursive test for the signed word problem. -/
theorem rePred_freeGroup_mk_eq_one : REPred (fun w : List (A × Bool) =>
    FreeGroup.mk w = (1 : FreeGroup A)) :=
  (Primrec.eq.comp primrec_mk (const 1)).computablePred.to_re

/-- A finite presentation gives an RE word problem, also for a finite alphabet of elements
that need not generate the whole group. -/
theorem hasREWordProblem_of_isFinitelyPresented (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    HasREWordProblem G := by
  classical
  intro B _ _ f
  obtain ⟨n, π, hπ, s, hs, hk⟩ := Group.IsFinitelyPresented.out (G := G)
  let _ : Fintype s := hs.fintype
  let _ : Primcodable s := Primcodable.ofEquiv (Fin (Fintype.card s)) (Fintype.equivFin s)
  let lift : B → FreeGroup (Fin n) := Function.surjInv hπ ∘ f
  have hlift (b : B) : π (lift b) = f b := Function.rightInverse_surjInv hπ (f b)
  let conjugate (t : FreeGroup (Fin n) × (s × Bool)) :=
    t.1 * (bif t.2.2 then t.2.1.val else t.2.1.val⁻¹) * t.1⁻¹
  have hp : Primrec conjugate := by
    have hval : Primrec (Subtype.val : s → FreeGroup (Fin n)) := Primrec.dom_finite _
    exact primrec_free_mul.comp
      (primrec_free_mul.comp fst (Primrec.cond (snd.comp snd)
        (hval.comp (fst.comp snd)) (primrec_free_inv.comp (hval.comp (fst.comp snd)))))
      (primrec_free_inv.comp fst)
  have hrepr : ∀ g : FreeGroup (Fin n), g ∈ Subgroup.normalClosure s ↔
      ∃ l : List (FreeGroup (Fin n) × (s × Bool)), (l.map conjugate).prod = g := by
    intro g
    constructor
    · intro hg
      rw [Subgroup.normalClosure, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hg
      obtain ⟨l, hm, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
      have hconj (x : FreeGroup (Fin n))
          (hx : x ∈ Group.conjugatesOfSet s ∪ (Group.conjugatesOfSet s)⁻¹) :
          ∃ t, conjugate t = x := by
        rcases hx with hx | hx
        · obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
          obtain ⟨c, rfl⟩ := isConj_iff.mp hc
          exact ⟨(c, ⟨a, ha⟩, true), rfl⟩
        · obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp
            (show x⁻¹ ∈ Group.conjugatesOfSet s from hx)
          obtain ⟨c, hc⟩ := isConj_iff.mp hc
          exact ⟨(c, ⟨a, ha⟩, false), by
            have hi := congrArg Inv.inv hc
            simpa [conjugate, mul_assoc] using hi⟩
      have hmap : ∀ k : List (FreeGroup (Fin n)),
          (∀ x ∈ k, ∃ t, conjugate t = x) → ∃ w, List.map conjugate w = k := by
        intro k
        induction k with
        | nil => exact fun _ => ⟨[], rfl⟩
        | cons x k ih =>
          intro h
          obtain ⟨t, ht⟩ := h x List.mem_cons_self
          obtain ⟨w, hw⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
          exact ⟨t :: w, by simp [ht, hw]⟩
      obtain ⟨w, hw⟩ := hmap l (fun x hx => hconj x (hm x hx))
      exact ⟨w, congrArg List.prod hw⟩
    · rintro ⟨l, rfl⟩
      apply Subgroup.list_prod_mem
      simp only [List.mem_map]
      rintro _ ⟨⟨c, a, b⟩, _, rfl⟩
      have ha := Subgroup.subset_normalClosure a.property
      cases b
      · exact (inferInstance : (Subgroup.normalClosure s).Normal).conj_mem _
          (Subgroup.inv_mem _ ha) c
      · exact (inferInstance : (Subgroup.normalClosure s).Normal).conj_mem _ ha c
  let check (w : List B) (l : List (FreeGroup (Fin n) × (s × Bool))) : Bool :=
    (l.map conjugate).prod == (w.map lift).prod
  have hc : Primrec₂ check :=
    Primrec.beq.comp (primrec_prod_map_free hp |>.comp snd)
      (primrec_prod_map_free (Primrec.dom_finite lift) |>.comp fst) |>.to₂
  refine (rePred_exists_of_primrec hc).of_eq fun w => ?_
  simp only [check, beq_iff_eq, ← hrepr, hk, MonoidHom.mem_ker,
    map_list_prod, List.map_map]
  rw [show (⇑π ∘ lift) = f from funext hlift]
  rfl

end FreeWords
end NilpotentRegister
