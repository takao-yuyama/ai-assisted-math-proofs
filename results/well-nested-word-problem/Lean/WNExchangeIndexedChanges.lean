import WNExchangeExpansionTest
import Mathlib.Data.List.Nodup

/-! The normalized donor in each role uses only its own replacement sample
and a prefix of the fixed baseline. The roles may have different maps into
the group. -/
namespace WellNestedWordProblem.Exchange.IndexedChanges
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.AllProducts WellNestedWordProblem.Exchange.ExpansionTest WellNestedWordProblem.Exchange.Baseline
variable {J X G : Type} [Group G] [DecidableEq J]

def pairs (keys : List J) (f : J→X→G) (base donor : J→X) :=
  keys.map (fun j => (f j (base j),f j (donor j)))

theorem changes_at (keys : List J) (nd : keys.Nodup) (f : J→X→G) (base : J→X) (p : G) :
    ∃ Z : J→X→G,
      (∀j∈keys, ∃ pre : List J,pre.Sublist keys ∧ ∀x,Z j x=conjugate (p*(pre.map (fun t => f t (base t))).prod) (f j x*(f j (base j))⁻¹)) ∧
      ∀ donor : J→X, alternatives id p (pairs keys f base donor)=keys.map (fun j => Z j (donor j)) := by
  induction keys generalizing p with
  | nil => exact ⟨fun _ _ => 1,by simp,fun _ => rfl⟩
  | cons j js ih =>
    have ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    obtain ⟨V,hv,tail⟩ := ih uniq (p*f j (base j))
    let Z (k : J) (x : X) := if k=j then conjugate p (f j x*(f j (base j))⁻¹) else V k x
    have keep (k : J) (hk : k∈js) (x) : Z k x=V k x := by simp [Z,show k≠j from fun eq => notin (eq ▸ hk)]
    refine ⟨Z,?_,?_⟩
    · intro k hk; rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨[],by simp,fun x => by simp [Z]⟩
      · obtain ⟨ls,sub,eq⟩ := hv k h
        exact ⟨j::ls,sub.cons_cons j,fun x => by rw [keep k h,eq]; simp [mul_assoc]⟩
    · intro donor
      change conjugate p (f j (donor j)*(f j (base j))⁻¹) :: alternatives id (p*f j (base j)) (pairs js f base donor) = _
      rw [tail,List.map_cons,List.map_congr_left (l:=js) (fun k hk => (keep k hk (donor k)).symm)]
      simp [Z]

omit [Group G] in
theorem mask_for (ks : List J) (nd : ks.Nodup) (f : J→X→G) (base donor : J→X) (bits : List Bool) :
    ∃ mask : J→Bool, select (pairs ks f base donor) bits=ks.map (fun j => f j (if mask j then donor j else base j)) := by
  induction ks generalizing bits with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons j js ih =>
    have ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨tail,eq⟩ := ih rest bits.tail
    let mask (i : J) := if i=j then bits.headD false else tail i
    have lower : js.map (fun k => f k (if mask k then donor k else base k))=
        js.map (fun k => f k (if tail k then donor k else base k)) := by
      apply List.map_congr_left; intro k hk
      simp [mask,show k≠j from fun h => fresh (h ▸ hk)]
    refine ⟨mask,?_⟩
    rw [List.map_cons,lower]
    cases bits with
    | nil => simpa [pairs,select,mask] using eq
    | cons b bs => cases b <;> simpa [pairs,select,mask] using eq

omit [Group G] [DecidableEq J] in
theorem none (ks : List J) (f : J→X→G) (base donor : J→X) :
    select (pairs ks f base donor) []=ks.map (fun j => f j (base j)) := by
  induction ks with | nil => rfl | cons j js ih => simp [pairs,select] at ih ⊢; exact ih

theorem subproducts (ks : List J) (nd : ks.Nodup) (f : J→X→G) (base donor : J→X) (c : G) (qs : List (Bool×G)) (y : G)
    (ok : ∀mask : J→Bool, equation ((true,c)::qs) (ks.map (fun j => f j (if mask j then donor j else base j))).prod=y) :
    let x₀ := (ks.map (fun j => f j (base j))).prod
    ∀ t : List G,t.Sublist (alternatives id 1 (pairs ks f base donor)) →
      t.prod*tailValue (conjugators x₀ (x₀*c) qs) t.prod=1 := by
  let ps := pairs ks f base donor
  have test : WellNestedWordProblem.Exchange.AllProducts.test id ps ((true,c)::qs) := by
    intro bits
    apply normalized_unit
    rw [product_eq]
    obtain ⟨mask,match_⟩ := mask_for ks nd f base donor bits
    have same := ok mask
    have old := ok (fun _ => false)
    simpa [ps,match_,none] using same.trans old.symm
  simpa [ps,none] using detach id ps c qs test

#print axioms changes_at
#print axioms subproducts
end WellNestedWordProblem.Exchange.IndexedChanges
