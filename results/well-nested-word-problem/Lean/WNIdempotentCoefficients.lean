import WNPathCoefficients

/-! In a composition of two substitutions of one idempotent shape, the
entire coefficient tuple of every active row is left- and right-scaled
at its ends. The scaling constants depend only on the outer substitution
and on the constant rows of the inner substitution. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape
variable {I G : Type} [Group G]

inductive Coeffs (G : Type)
  | single (c : G)
  | next (c : G) (v : Coeffs G)

def Row.coeffs {s : List I} : Row G s→Coeffs G
  | .endRow c => .single c
  | .next c r => .next c r.coeffs

def Coeffs.left (l : G) : Coeffs G→Coeffs G
  | .single c => .single (l*c)
  | .next c v => .next (l*c) v

def Coeffs.right (r : G) : Coeffs G→Coeffs G
  | .single c => .single (c*r)
  | .next c v => .next c (v.right r)

def Coeffs.splice : Coeffs G→Coeffs G→Coeffs G
  | .single c,b => b.left c
  | .next c v,b => .next c (v.splice b)

theorem Coeffs.left_left (l r : G) (v : Coeffs G) : (v.left r).left l=v.left (l*r) := by
  cases v <;> simp [left,mul_assoc]

theorem Coeffs.splice_last (v : Coeffs G) (c : G) : v.splice (.single c)=v.right c := by
  induction v with
  | single => rfl
  | next a v ih => simp [splice,right,ih]

theorem coeffs_lead {v : List I} (l : G) (w : Row G v) : (lead (·*·) l w).coeffs=w.coeffs.left l := by
  cases w <;> rfl

theorem coeffs_join {u v : List I} (p : Row G u) (q : Row G v) :
    (join (·*·) p q).coeffs=p.coeffs.splice q.coeffs := by
  induction p with
  | endRow c => exact coeffs_lead c q
  | next c r ih => simp [join,Row.coeffs,Coeffs.splice,ih]

private theorem dead {A : Type} [Monoid A] {s : I→List I} (beta : I→A) {u : List I}
    (p : Row A u) (inactive : ∀ i∈u,s i=[]) : ∃ g : A,∀ (G : Type) [Group G] (f : A→*G)
    (B : ∀i,Row G (s i)), (∀ i,s i=[] → (B i).coeffs=.single (f (beta i))) →
    (subst (·*·) B (p.map f)).coeffs=.single (f g) := by
  induction p with
  | endRow c => exact ⟨c,fun _ _ _ _ _ => rfl⟩
  | @next i v c r ih =>
    obtain ⟨g,hg⟩ := ih (fun k hk => inactive k (List.mem_cons_of_mem _ hk))
    refine ⟨c*(beta i*g),fun G _ f B agrees => ?_⟩
    simp only [Row.map,subst,coeffs_lead,coeffs_join,agrees i (inactive i (by simp)),
      hg G f B agrees,Coeffs.splice,Coeffs.left,map_mul]

private theorem single_active {A : Type} [Monoid A] {s : I→List I} (beta : I→A) (j : I)
    {u : List I} (p : Row A u) (once : u.Nodup) (has : j∈u) (other : ∀ i∈u,i≠j → s i=[]) :
    ∃ l r : A,∀ (G : Type) [Group G] (f : A→*G) (B : ∀i,Row G (s i)),
    (∀ i,s i=[] → (B i).coeffs=.single (f (beta i))) →
    (subst (·*·) B (p.map f)).coeffs=(((B j).coeffs.right (f r)).left (f l)) := by
  induction p with
  | endRow => simp at has
  | @next i v c p ih =>
    by_cases same : i=j
    · subst i
      have never := (List.nodup_cons.mp once).1
      obtain ⟨g,hg⟩ := dead beta p (fun k hk => other k (List.mem_cons_of_mem _ hk)
        (fun eq => never (eq ▸ hk)))
      exact ⟨c,g,fun G _ f B agrees => by
        simp only [Row.map,subst,coeffs_lead,coeffs_join,hg G f B agrees,Coeffs.splice_last]⟩
    · have hin : j∈v := (List.mem_cons.mp has).resolve_left (Ne.symm same)
      obtain ⟨l,r,h⟩ := ih (List.nodup_cons.mp once).2 hin (fun k hk => other k (List.mem_cons_of_mem _ hk))
      refine ⟨c*(beta i*l),r,fun G _ f B agrees => ?_⟩
      simp only [Row.map,subst,coeffs_lead,coeffs_join,agrees i (other i (by simp) same),
        Coeffs.splice,h G f B agrees,Coeffs.left_left,map_mul]

/-- The two boundary factors already belong to the source monoid and work
under every interpretation of its elements in a group. -/
theorem idempotent_row_natural {A : Type} [Monoid A] {s : Shape I} (idem : s*s=s) (beta : I→A)
    (j : I) (active : s.slots j≠[]) (p : Row A (s.slots j)) :
    ∃ l r : A,∀ (G : Type) [Group G] (f : A→*G) (B : ∀i,Row G (s.slots i)),
    (∀ i,s.slots i=[] → (B i).coeffs=.single (f (beta i))) →
    (subst (·*·) B (p.map f)).coeffs=(((B j).coeffs.right (f r)).left (f l)) := by
  obtain ⟨a,b,eq,_,_,h⟩ := idempotent_slot idem j active
  apply single_active beta j p (no_repeat s j)
  · simp [eq]
  · intro i hi ne
    apply h i
    simpa [eq,ne] using hi

theorem idempotent_row {s : Shape I} (idem : s*s=s) (beta : I→G)
    (j : I) (active : s.slots j≠[]) (p : Row G (s.slots j)) :
    ∃ l r : G,∀ (B : ∀i,Row G (s.slots i)),(∀ i,s.slots i=[] → (B i).coeffs=.single (beta i)) →
    (subst (·*·) B p).coeffs=(((B j).coeffs.right r).left l) := by
  obtain ⟨l,r,h⟩ := idempotent_row_natural idem beta j active p
  have eq {v : List I} (w : Row G v) : w.map (MonoidHom.id G)=w := by
    induction w <;> simp_all [Row.map]
  exact ⟨l,r,fun B agrees => by simpa only [eq,MonoidHom.id_apply] using h G (MonoidHom.id G) B agrees⟩

#print axioms idempotent_row
end WellNestedWordProblem.PathCoefficients
