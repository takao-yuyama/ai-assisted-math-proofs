import WNExchangeBlockFamily

/-! A signed chain becomes a finite list of slots with its actual
switches and a terminal unit coefficient. Reversing an independent
product normalizes a negative initial sign without changing atom bounds
or coefficient radii. -/
namespace WellNestedWordProblem.Exchange.ChainEncoding
open WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.OriginalSwitches WellNestedWordProblem.Exchange.SliceProbability
open WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.Factorization WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.ChainRadius
variable {G H T Y : Type} [Group G]

def slots : Chain G→List (Bool×G)
  | .end_ s => [(s,1)]
  | .step s c t => (s,c)::slots t

omit [Group G] in
def flip : Chain G→Chain G
  | .end_ s => .end_ (!s)
  | .step s c t => .step (!s) c (flip t)

@[simp] theorem size_slots (t : Chain G) : (slots t).length=arity t := by induction t <;> simp [slots,arity, *]
theorem slot_switches (t : Chain G) : ((original (slots t)).map Prod.snd)=switches t := by
  induction t with
  | end_ b => rfl
  | step b c t ih =>
    cases t with
    | end_ z => by_cases sz : b=z <;> simp [original,slots,switches,first,junction,sz]
    | step z a t =>
      change ((if b=z then [] else [(b,c)]) ++ original (slots (.step z a t))).map Prod.snd =
        junction b z c ++ switches (.step z a t)
      rw [List.map_append,ih]
      by_cases same : b=z <;> simp [junction,same]

theorem slot_read (t : Chain (H→G)) (s : H) (x : G) :
    equation ((slots t).map (fun q => (q.1,q.2 s))) x=run x (point s t) := by
  induction t with
  | end_ b => simp [slots,equation,run,point]
  | step b c t ih =>
    change signed b x*c s*equation ((slots t).map (fun q => (q.1,q.2 s))) x=_
    rw [ih]; rfl

theorem slot_bound {e : T→G} {r : Nat} (t : Chain (H→G)) (h : All e r t) :
    ∀z∈slots t,Uniform e r z.2 := by
  induction t with
  | end_ b => intro z hz; obtain rfl := List.mem_singleton.mp hz; exact mono (unit e) (Nat.zero_le r)
  | step b c t ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl|hm
    · exact h.1
    · exact ih h.2 z hm

omit [Group G] in
theorem flip_first (t : Chain G) : first (flip t)= !(first t) := by cases t <;> rfl
omit [Group G] in
theorem flip_arity (t : Chain G) : arity (flip t)=arity t := by induction t <;> simp [flip,arity, *]
omit [Group G] in
theorem flip_switches (t : Chain G) : switches (flip t)=switches t := by
  induction t with
  | end_ => rfl
  | step b c t ih => simp only [flip,switches,flip_first,ih]; cases b <;> cases first t <;> rfl
theorem flip_bound {e : T→G} {r : Nat} (t : Chain (H→G)) (h : All e r t) : All e r (flip t) := by
  induction t with
  | end_ => trivial
  | step b c t ih => exact ⟨h.1,ih h.2⟩
theorem flip_run (t : Chain (H→G)) (i : H) (x : G) : run x⁻¹ (point i (flip t))=run x (point i t) := by
  induction t with
  | end_ b => cases b <;> simp [flip,point,run,signed]
  | step b c t ih => cases b <;> simp [flip,point,run,signed,ih]

def reverseCoords (L : Nat) (A : Type) : (Fin L→A)≃(Fin L→A) where
  toFun z i := z i.rev
  invFun z i := z i.rev
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp

theorem reverse_prod {L : Nat} (f : Fin L→G) :
    (List.ofFn (fun i => (f i.rev)⁻¹)).prod=(List.ofFn f).prod⁻¹ := by
  have rev : List.ofFn (fun i => f i.rev)=(List.ofFn f).reverse := by
    rw [List.ofFn_eq_map,List.ofFn_eq_map,←List.map_reverse,List.finRange_reverse,List.map_map]; rfl
  change (List.ofFn ((·⁻¹) ∘ (fun i => f i.rev))).prod=_
  rw [←List.map_ofFn,rev,List.map_reverse,List.prod_inv_reverse]

def inverted {e : T→G} {L r : Nat} {δ : ℝ} {g : Y→G} (z : Factors e L r δ Y g) :
    Factors e L r δ Y (fun y => (g y)⁻¹) := by
  refine ⟨z.domain,z.coords.trans (reverseCoords L z.domain),fun i x => (z.factor i.rev x)⁻¹,
    fun i x => (z.bounded i.rev x).inv,?_,?_⟩
  · intro i g
    exact (chance_mono _ (fun _ eq => inv_eq_iff_eq_inv.mp eq)).trans (z.atoms i.rev g⁻¹)
  · intro y; rw [z.reads]
    exact (reverse_prod (fun i => z.factor i (z.coords y i))).symm

theorem encoded {d : Nat} (C : Chain (H→G)) (sz : arity C=d+1) (positive : first C=true) :
    ∃ (sg : Fin d→Bool) (head : H→G) (cf : H→Fin d→G), slots C=WellNestedWordProblem.Exchange.AtNormalForm.originalSlots head cf sg := by
  have front : ∃c qs,slots C=(true,c)::qs := by
    cases C with
    | end_ b => exact ⟨1,[],by simpa [first,slots] using positive⟩
    | step b c t => exact ⟨c,slots t,by simp [first] at positive; simp [slots,positive]⟩
  obtain ⟨c,qs,shape⟩ := front
  have len : qs.length=d := by have h := size_slots C; rw [shape,sz] at h; simp at h; exact h
  let get (i : Fin d) := qs[i.val]'(by rw [len]; exact i.isLt)
  refine ⟨fun i => (get i).1,c,fun h i => (get i).2 h,?_⟩
  rw [shape]
  congr 1
  apply List.ext_getElem <;> simp [WellNestedWordProblem.Exchange.IndexedCoefficients.original,len,get]

#print axioms encoded
#print axioms inverted
end WellNestedWordProblem.Exchange.ChainEncoding
