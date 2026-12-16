import WNGeometryIsolatedFaces

/-! Extract finitely many actual null relators. Paired edges in the same
peripheral coset cut a bounded face into two strictly shorter faces.
Consequently the linear bounded-perimeter filling is a linear-area
relative presentation, with peripheral multiplication charged zero. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left' MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product

private theorem rotate_sound {f : L→G} (a b : List L) (null : read f (a++b)=𝟙) : read f (b++a)=𝟙 := by
  rw [read_append] at null
  rw [read_append,MullerSchupp.PathGrowth.inv_unique null,GroupLaw.inv_mul]

theorem small_relators (m : Marking ev) (P : Presentation A) (K : Nat)
    (proper : ∀ j, ∃ es : List G, ∀ h, Peripheral A j h →
      (∃ n, n≤K ∧ Detour (withMarking m P) j 𝟙 h n) → h∈es) :
    ∃ rels : List (List (Tagged T A)), (∀ r∈rels, read (value ev) r=𝟙) ∧
    ∀ w, w.length≤K → read (value ev) w=𝟙 →
      ∃ c≤2^w.length, Relation m P (·∈rels) w [] c := by
  classical
  obtain ⟨pool,split⟩ := finite_isolated m P K proper
  let rels := (words pool K).filter (fun w => decide (read (value ev) w=𝟙))
  refine ⟨rels,fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2,?_⟩
  intro w bound null
  generalize hsize : w.length=n at bound ⊢
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    rcases split w (by omega) null with all | paired
    · have mem : w∈rels := List.mem_filter.mpr ⟨words_mem pool (by omega) all,by simp [null]⟩
      exact ⟨1,Nat.one_le_pow _ _ (by decide),.relator w mem⟩
    obtain ⟨pre,post,mid,tail,j,h,k,hh,hk,form,around,hm⟩ := paired
    let v := value (A:=A) ev
    let t := read v mid
    let ht := h⋆t
    let htk := ht⋆k
    let eH : Tagged T A := .peripheral j h hh
    let eT : Tagged T A := .peripheral j t hm
    let eK : Tagged T A := .peripheral j k hk
    let eHT : Tagged T A := .peripheral j ht ((P.subgroup j).mult hh hm)
    let eHTK : Tagged T A := .peripheral j htk ((P.subgroup j).mult ((P.subgroup j).mult hh hm) hk)
    have turn : (eH::post)++pre=eH::(mid++(eK::tail)) := congrArg (eH::·) around
    have rot := rotate_sound pre (eH::post) (by rwa [←form] : read (value ev) (pre++eH::post)=𝟙)
    rw [turn] at rot
    have smaller : mid.length+tail.length+2=n := by
      have l := congrArg List.length around
      rw [form] at hsize
      simp only [List.length_append,List.length_cons] at *
      omega
    let inner := mid++reverseTags m P [eT]
    let outer := eHTK::tail
    have il : inner.length=mid.length+1 := by simp [inner,reverseTags]
    have ol : outer.length=tail.length+1 := rfl
    have iz : read v inner=𝟙 := by simp [inner,v,eT,t,value,MullerSchupp.GrammarDifferences.read]
    have oz : read v outer=𝟙 := by
      simpa [outer,v,eHTK,htk,ht,t,eH,eK,read_append,MullerSchupp.GrammarDifferences.read,value,GroupLaw.assoc] using rot
    obtain ⟨a,ac,af⟩ := ih inner.length (by omega) inner iz rfl (by omega)
    obtain ⟨b,bc,bf⟩ := ih outer.length (by omega) outer oz rfl (by omega)
    have innerSolve := Relation.solveNull mid [eT] af
    have m1 : Relation m P (·∈rels) [eH,eT] [eHT] 0 := .perMult j h t hh hm
    have m2 : Relation m P (·∈rels) [eHT,eK] [eHTK] 0 := .perMult j ht k ((P.subgroup j).mult hh hm) hk
    have m3 : Relation m P (·∈rels) [eH,eT,eK] [eHTK] 0 := (m1.suffixWord [eK]).trans m2
    have ch := Relation.prefixWord [eH] (Relation.suffixWord (eK::tail) innerSolve)
    have shrink : Relation m P (·∈rels) ((eH::post)++pre) outer a := by
      rw [turn]
      simpa [outer,List.append_assoc] using ch.trans (m3.suffixWord tail)
    have closed := Relation.rotateNull pre (eH::post) (shrink.trans bf)
    have cost : a+b≤2^n := by
      have ai := Nat.pow_le_pow_right (by decide : 0<2) (show inner.length≤n-1 by omega)
      have bi := Nat.pow_le_pow_right (by decide : 0<2) (show outer.length≤n-1 by omega)
      have nn : n=n-1+1 := by omega
      calc a+b ≤ 2^(n-1)+2^(n-1) := Nat.add_le_add (ac.trans ai) (bc.trans bi)
           _ = 2^n := by
             calc _ = 2^(n-1)*2 := by omega
                  _ = 2^((n-1)+1) := (Nat.pow_succ ..).symm
                  _ = 2^n := by rw [←nn]
    exact ⟨_,cost,form ▸ closed⟩

/-- Literal finite list of relators and a linear bound on the number
of uses in a derivation of every unit word, with full group values on
the peripheral alphabet. Conversely every derivation preserves value. -/
theorem finite_relative_presentation (m : Marking ev) (P : Presentation A) (embedded : HyperbolicallyEmbedded m P) :
    ∃ (rels : List (List (Tagged T A))) (L : Nat),
      (∀ r∈rels, read (value ev) r=𝟙) ∧
      ∀ w, read (value ev) w=𝟙 ↔ ∃ c≤L*w.length, Relation m P (·∈rels) w [] c := by
  classical
  obtain ⟨⟨C,hyp⟩,proper⟩ := embedded
  let K := 4*(C+1)
  obtain ⟨rels,valid,small⟩ := small_relators m P K (fun i => proper i K)
  refine ⟨rels,2^K,valid,fun w => ⟨?_,?_⟩⟩
  · intro z
    obtain ⟨n,bn,fill⟩ := linear_bounded_filling m P C hyp w z
    have count {v : List (Tagged T A)} {n : Nat} (f : BoundedFilling (value ev) K v n) :
        ∃ d≤2^K*n, Relation m P (·∈rels) v [] d := by
      induction f with
      | empty => exact ⟨0,by simp,.refl []⟩
      | @cut w1 w2 u v tail k turn eq perimeter rest ih =>
        obtain ⟨r,cr,fr⟩ := ih
        let boundary := u++reverseTags m P v
        have len : boundary.length≤K := by simpa [boundary,reverseTags] using perimeter
        have zero : read (value ev) boundary=𝟙 := by simp [boundary,read_append,eq]
        obtain ⟨s,cs,fs⟩ := small boundary len zero
        have rel := Relation.solveNull u v fs
        have right := (Relation.suffixWord tail rel).trans fr
        rw [←turn] at right
        exact ⟨s+r,by
          have maxS := Nat.pow_le_pow_right (by decide : 0<2) len
          rw [Nat.mul_succ]; omega,Relation.rotateNull w1 w2 right⟩
    obtain ⟨d,bd,r⟩ := count fill
    exact ⟨d,Nat.le_trans bd (Nat.mul_le_mul_left _ bn),r⟩
  · rintro ⟨_,_,rel⟩
    exact rel.sound valid

#print axioms finite_relative_presentation
end WellNestedWordProblem.Geometry.Electric
