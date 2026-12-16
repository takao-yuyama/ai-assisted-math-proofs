import WNExchangeSample
import WNExchangeMixed

/-! The two literal exchanges that produce the local mixed equation. -/
namespace WellNestedWordProblem.Exchange.FourWord
open WellNestedWordProblem.Exchange.Positions WellNestedWordProblem.Exchange.Word
open WellNestedWordProblem.Exchange.Mixed (conjugate signed F)
variable {I T G : Type} [Group G]

/-- A literal may lie on either side of the mask if the two donors agree
there. All differing literals must have the prescribed common choice. -/
def Compatible (m : List Bool) (a b : List T) (v : Bool) : Prop :=
  ∀ q ∈ (m.zip a).zip b, q.1.1 = v ∨ q.1.2 = q.2

theorem compatible_choice (m : List Bool) (a b : List T) (t : Bool)
    (la : m.length = a.length) (lb : m.length = b.length) (h : Compatible m a b t) :
    overlay m a b = if t then b else a := by
  induction m generalizing a b with
  | nil => cases a <;> cases b <;> simp_all [overlay]
  | cons v m ih =>
    cases a with
    | nil => simp at la
    | cons x a =>
      cases b with
      | nil => simp at lb
      | cons y b =>
        have hd := h ((v,x),y) (by simp)
        have ht := ih a b (by simpa using la) (by simpa using lb) (fun q hq => h q (by simp [hq]))
        change (if v then y else x) :: overlay m a b = _
        rw [ht]
        cases v <;> cases t <;> simp_all

structure Trial (I T : Type) where
  front : List T
  back : List T
  old : I → List T
  new : I → List T

def Trial.word (p : Trial I T) (keys : List I) (donor : Bool) :=
  p.front ++ (keys.flatMap (if donor then p.new else p.old)) ++ p.back

def Mask (pre tail : List Bool) (flags : I → List Bool) (keys : List I) :=
  pre ++ keys.flatMap flags ++ tail

structure Cut (p : Trial I T) (keys : List I) (lead tail : List Bool) (flags : I → List Bool)
    (pick : I → Bool) : Prop where
  front : lead.length = p.front.length
  back : tail.length = p.back.length
  old : ∀ j ∈ keys, (flags j).length = (p.old j).length
  new : ∀ j ∈ keys, (flags j).length = (p.new j).length
  agree : ∀ j ∈ keys, Compatible (flags j) (p.old j) (p.new j) (pick j)

theorem local_overlay (p : Trial I T) (keys : List I) (lead tail : List Bool) (flags : I → List Bool)
    (pick : I → Bool) (shape : Cut p keys lead tail flags pick) :
    overlay (Mask lead tail flags keys) (p.word keys false) (p.word keys true) =
      p.front ++ keys.flatMap (fun j => if pick j then p.new j else p.old j) ++ p.back := by
  have insert (ks : List I) (sub : ks ⊆ keys) :
      overlay (ks.flatMap flags ++ tail) (ks.flatMap p.old ++ p.back) (ks.flatMap p.new ++ p.back) =
      ks.flatMap (fun j => if pick j then p.new j else p.old j) ++ p.back := by
    induction ks with
    | nil => exact overlay_fixed _ _ shape.back
    | cons j js ih =>
      have hj := sub (by simp : j∈j::js)
      simp only [List.flatMap_cons,List.append_assoc]
      rw [overlay_append _ _ _ _ _ _ (shape.old _ hj) (shape.new _ hj),
        compatible_choice _ _ _ _ (shape.old _ hj) (shape.new _ hj) (shape.agree _ hj)]
      rw [ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
  simp only [Mask,Trial.word,Bool.false_eq_true,ite_false,ite_true,List.append_assoc]
  rw [overlay_append _ _ _ _ _ _ shape.front shape.front,overlay_fixed _ _ shape.front,insert keys (fun _ h => h)]

structure Reads (e : T → G) (p : Trial I T) (keys : List I) (coeff : I → G)
    (sign : I → Bool) (u v h h' : G) : Prop where
  front : value e p.front = v
  back : value e p.back = u
  old : ∀ j ∈ keys, value e (p.old j) = conjugate (coeff j) (signed (sign j) (u*h*v))
  new : ∀ j ∈ keys, value e (p.new j) = conjugate (coeff j) (signed (sign j) (u*h'*v))

theorem local_value (e : T → G) (p : Trial I T) (keys : List I) (lead tail : List Bool)
    (flags : I → List Bool) (coeff : I → G) (sign pick : I → Bool) (u v h h' : G)
    (shape : Cut p keys lead tail flags pick) (reads : Reads e p keys coeff sign u v h h') :
    value e (overlay (Mask lead tail flags keys) (p.word keys false) (p.word keys true)) =
      F h u v h' (keys.map (fun j => (coeff j,sign j,pick j))) := by
  rw [local_overlay p keys lead tail flags pick shape,value_append,value_append,reads.front,reads.back]
  unfold F
  simp only [List.map_map,Function.comp_def]
  congr 2
  induction keys with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons,value_append,List.map_cons,List.prod_cons]
    have tailReads : Reads e p js coeff sign u v h h' :=
      ⟨reads.front,reads.back,fun i hi => reads.old _ (by simp [hi]),fun i hi => reads.new _ (by simp [hi])⟩
    have tailCut : Cut p js lead tail flags pick :=
      ⟨shape.front,shape.back,fun i hi => shape.old _ (by simp [hi]),fun i hi => shape.new _ (by simp [hi]),
        fun i hi => shape.agree _ (by simp [hi])⟩
    rw [ih tailCut tailReads]
    cases he : pick j <;> simp [reads.old j (by simp),reads.new j (by simp)]

/-- A single mask works in both trials. The two resulting full words have
common outside letters and represent the identity. Their local segments
therefore give the required auxiliary-pair equation. -/
theorem four_words (e : T → G) (p q : Trial I T) (keys : List I) (lead tail : List Bool)
    (flags : I → List Bool) (coeff : I → G) (sign pick : I → Bool) (h h' u v u' v' : G)
    (sp : Cut p keys lead tail flags pick) (sq : Cut q keys lead tail flags pick)
    (rp : Reads e p keys coeff sign u v h h') (rq : Reads e q keys coeff sign u' v' h h')
    (left right : List T) :
    let m := Mask lead tail flags keys
    value e (left ++ overlay m (p.word keys false) (p.word keys true) ++ right) = 1 →
    value e (left ++ overlay m (q.word keys false) (q.word keys true) ++ right) = 1 →
    F h u v h' (keys.map (fun j => (coeff j,sign j,pick j))) =
    F h u' v' h' (keys.map (fun j => (coeff j,sign j,pick j))) := by
  intro m a b
  have eq := a.trans b.symm
  simp only [value_append,mul_left_inj,mul_right_inj] at eq
  exact (local_value e p keys lead tail flags coeff sign pick u v h h' sp rp).symm.trans
    (eq.trans (local_value e q keys lead tail flags coeff sign pick u' v' h h' sq rq))

#print axioms four_words
end WellNestedWordProblem.Exchange.FourWord
