import WNGraphPairWhiteheadPorts
namespace WellNestedWordProblem.GraphPair.Pattern
variable {S A E T:Type} (B:Pattern S A E T)

abbrev Occupied (x:S→ℕ) (t:T) := {v:Vertices x // t∈B.used (B.core v.1)}

private def restrict {V:Type} {U W P Q:V→Prop} (m:Subtype U ≃ Subtype W)
    (pin:∀v,P v → U v) (qin:∀v,Q v → W v)
    (take:∀u:Subtype U,P u.val ↔ Q (m u).val) : Subtype P ≃ Subtype Q where
  toFun u := ⟨(m ⟨u.val,pin _ u.property⟩).val,(take _).mp u.property⟩
  invFun v := ⟨(m.symm ⟨v.val,qin _ v.property⟩).val,(take _).mpr (by
    rw [m.apply_symm_apply]; exact v.property)⟩
  left_inv u := by
    apply Subtype.ext
    exact congrArg (fun a:Subtype U=>a.val) (m.symm_apply_apply ⟨u.val,pin _ u.property⟩)
  right_inv v := by
    apply Subtype.ext
    exact congrArg (fun a:Subtype W=>a.val) (m.apply_symm_apply ⟨v.val,qin _ v.property⟩)

noncomputable def positiveStep {x:S→ℕ} (g:Gluing B.table x) (t:T) (e:E) (dir:B.dir t=(e,true)) :
    B.Occupied x t ≃ B.Occupied x (B.next t) := by
  apply restrict (B.across g e)
  · intro v h; exact ⟨t,Or.inl ⟨h,dir⟩⟩
  · intro v h; exact ⟨t,Or.inr ⟨h,by rw [dir]; rfl⟩⟩
  · intro u
    have links := congrArg Prod.snd (B.across_labels g e u)
    change B.neighbor u.val.1 (e,true)=B.core ((B.across g e) u).val.1 at links
    exact links ▸ ((B.splice u.val.1 (e,true) u.property t).1 dir)

noncomputable def negativeStep {x:S→ℕ} (g:Gluing B.table x) (t:T) (e:E) (dir:B.dir t=(e,false)) :
    B.Occupied x t ≃ B.Occupied x (B.next t) := by
  apply Equiv.symm
  apply restrict (B.across g e)
  · intro v h; exact ⟨t,Or.inr ⟨h,by rw [dir]; rfl⟩⟩
  · intro v h; exact ⟨t,Or.inl ⟨h,dir⟩⟩
  · intro u
    have links := congrArg Prod.snd (B.across_labels g e u)
    change B.neighbor u.val.1 (e,true)=B.core ((B.across g e) u).val.1 at links
    exact links ▸ ((B.splice u.val.1 (e,true) u.property t).2 (by rw [dir]; rfl))

noncomputable def step {x:S→ℕ} (g:Gluing B.table x) (t:T) : B.Occupied x t ≃ B.Occupied x (B.next t) :=
  match h:B.dir t with
  | (e,true) => B.positiveStep g t e h
  | (e,false) => B.negativeStep g t e h

/-- The actual lifted multicycle obtained by splicing the labelled
Whitehead germs. Distinct turns of a target curve remain distinct. -/
noncomputable def cycles {x:S→ℕ} (g:Gluing B.table x) : Equiv.Perm (Σt,B.Occupied x t) :=
  Equiv.sigmaCongr B.next (B.step g)

theorem cycles_lift {x:S→ℕ} (g:Gluing B.table x) (u:Σt,B.Occupied x t) :
    (B.cycles g u).1=B.next u.1 := rfl

noncomputable def incidencesEquivOccupied (x:S→ℕ) (t:T) :
    Incidences x (fun s=>B.table.turns s t) ≃ B.Occupied x t := by
  classical
  refine {
    toFun := fun h=>⟨origin h,?_⟩
    invFun := fun v=>⟨v.val.1,v.val.2,⟨0,?_⟩⟩
    left_inv := ?_
    right_inv := by rintro ⟨⟨s,k⟩,p⟩; rfl }
  · by_contra miss
    have n:=h.2.2.isLt
    change t∉B.used (B.core h.1) at miss
    simp [table,miss] at n
  · simp [table,v.property]
  · rintro ⟨s,k,j⟩
    obtain ⟨n,hn⟩ := j
    change n<(if t∈B.used (B.core s) then 1 else 0) at hn
    obtain rfl : n=0 := by split at hn <;> omega
    rfl

theorem admissible_cover [Fintype S] (base:T) {x:S→ℕ} (ok:x∈solutions (defect B.table base)) (nz:x≠0)
    (nonempty:∀s:S,(B.used (B.core s)).Nonempty) :
    ∃(g:Gluing B.table x) (n:ℕ),0<n ∧ (∀t,Nat.card (B.Occupied x t)=n) ∧
      ∀u:Σt,B.Occupied x t,(B.cycles g u).1=B.next u.1 := by
  obtain ⟨⟨g⟩,degrees⟩ := (equation_iff_gluable B.table base x).mp ok
  have hits (s:S) : ∃t,0<B.table.turns s t := by
    classical
    obtain ⟨t,h⟩ := nonempty s; exact ⟨t,by simp [table,h]⟩
  refine ⟨g,_,degree_pos B.table base hits ok nz,?_,B.cycles_lift g⟩
  intro t
  rw [←Nat.card_congr (B.incidencesEquivOccupied x t),Nat.card_eq_fintype_card]
  exact degrees t

end WellNestedWordProblem.GraphPair.Pattern
#print axioms WellNestedWordProblem.GraphPair.Pattern.admissible_cover
