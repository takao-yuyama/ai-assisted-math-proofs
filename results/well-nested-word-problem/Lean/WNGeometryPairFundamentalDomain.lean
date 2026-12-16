import WNGeometryPolePairFiniteness

/-! A compact fundamental region for a cyclic action on its punctured
boundary, obtained by the first entrance into an attracting
neighbourhood. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem first_entry (b:Int→Prop) (M N:Nat) (outside:¬b (-(M:Int))) (present:b N) :
    ∃k:Int,¬b k ∧ b (k+1) := by
  classical
  have seen:∃n:Nat,b (-(M:Int)+n) := ⟨M+N,by simpa using present⟩
  let t:=Nat.find seen
  have yes:b (-(M:Int)+t) := Nat.find_spec seen
  have nt:t≠0 := by intro z; rw [z] at yes; exact outside (by simpa using yes)
  obtain ⟨j,js⟩:=Nat.exists_eq_succ_of_ne_zero nt
  refine ⟨-(M:Int)+j,?_,?_⟩
  · intro hj; have low:=Nat.find_min' seen hj; change t≤j at low; omega
  · rw [js] at yes; simpa [add_assoc] using yes

theorem cocompact_punctured_pair (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n)) :
    ∃K:Set (Boundary (wordDistance m) (1:G)),IsCompact K ∧ K⊆({p,q}:Set _)ᶜ ∧
      ∀x∈({p,q}:Set _)ᶜ,∃k:Int,(boundaryAction m C hyp (h^k)) x∈K := by
  classical
  let X:=Boundary (wordDistance m) (1:G); let α:=boundaryAction m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  let _ : CompactSpace X := compact_boundary m C hyp
  obtain ⟨U,V,uo,vo,pu,qv,dis⟩ := t2_separation ne
  let f:=α h
  have qout:q∉closure U := isClosed_compl_iff.mpr vo |>.closure_subset_iff.mpr (fun _ hu=>Set.disjoint_left.mp dis hu) |>.mt (fun outside=>outside qv)
  have ii:Function.Injective (fun z:Int=>h⁻¹^z) := by intro a b eq; exact inj (by simpa using eq)
  have fq:f q=q := (fixes_power_iff m C hyp ii neg h).mpr ⟨1,by decide,by simp⟩
  let K:=Uᶜ∩f ⁻¹' closure U
  refine ⟨K,(uo.isClosed_compl.inter (isClosed_closure.preimage f.continuous)).isCompact,?_,?_⟩
  · rintro x ⟨out,into⟩ (eq|eq)
    · exact out (eq ▸ pu)
    · have e:x=q:=eq; exact qout ((show f x=q from e ▸ fq) ▸ into)
  · intro x inside
    have diff:x≠p∧x≠q := by simpa using inside
    have rev:Shadows m (repr p) (fun n=>(h⁻¹)⁻¹^n) := by simpa using pos
    obtain ⟨N,forward⟩:=north_south m C hyp p q inj pos neg U {x}ᶜ uo pu isClosed_singleton.isOpen_compl diff.2.symm
    obtain ⟨M,back⟩:=north_south m C hyp q p ii neg rev V {x}ᶜ vo qv isClosed_singleton.isOpen_compl diff.1.symm
    let b (k:Int):=α (h^k) x∈U
    have present:b N := by change α (h^(N:Int)) x∈U; rw [zpow_natCast]; exact forward N le_rfl x (fun w=>w rfl)
    have outside:¬b (-(M:Int)) := by
      have hit:=back M le_rfl x (fun w=>w rfl)
      change ¬α (h^(-(M:Int))) x∈U
      rw [zpow_neg,zpow_natCast,←inv_pow]; exact fun bad=>Set.disjoint_left.mp dis bad hit
    obtain ⟨k,no,yes⟩:=first_entry b M N outside present
    refine ⟨k,no,subset_closure ?_⟩
    change α h (α (h^k) x)∈U
    rw [←Homeomorph.mul_apply,←map_mul]
    change α (h^(k+1)) x∈U at yes; rwa [Int.add_comm,zpow_add,zpow_one] at yes

#print axioms cocompact_punctured_pair
end WellNestedWordProblem.Geometry.RayBoundary
