import WellNestedWordProblem.CubicalGeometry.FillingApproaches

/-! A normal factor turns into a peripheral unit side between two
geodesic cuts avoiding that coset. Its length in the ordinary metric
is the length of a conjugate inside the original filling kernel. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev}
  {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

theorem Hole.rebase [∀i,(N i).Normal] (a : Hole P N) (r : G) (mem : r∈carrier P a.tag) :
    ∃ h : N a.i, r*(h.val:G)*r⁻¹=a.effect := by
  have coset : (QuotientGroup.mk r : G ⧸ P a.i) = QuotientGroup.mk a.r := coset_mk_inj P a.i mem
  let t : P a.i := ⟨r⁻¹*a.r,QuotientGroup.eq.mp coset⟩
  let z : N a.i := ⟨t*a.h.val*t⁻¹,Subgroup.Normal.conj_mem inferInstance _ a.h.property _⟩
  refine ⟨z,?_⟩
  change r*((r⁻¹*a.r)*(a.h.val:G)*(r⁻¹*a.r)⁻¹)*r⁻¹ = a.r*(a.h.val:G)*a.r⁻¹
  group

theorem Hole.fixes (a : Hole P N) : a.effect • a.tag=a.tag := by
  apply (fixes_rep P a.i a.r a.effect).mpr
  simp [Hole.effect,mul_assoc]

structure Excursion (m : Marking ev) (a : Hole P N) (x : G) where
  incoming : TaggedArc m P
  peripheral : TaggedArc m P
  outgoing : TaggedArc m P
  from_ : incoming.path.first=x
  in_ : peripheral.path.first=incoming.path.last
  out_ : outgoing.path.first=peripheral.path.last
  to_ : outgoing.path.last=a.effect*x
  incoming_avoids : incoming.avoids a.tag
  outgoing_avoids : outgoing.avoids a.tag
  unit_ : peripheral.path.n=1
  tag_ : ∀i,peripheral.tag i=some a.tag
  value : ∃h : N a.i, h≠1 ∧ (wordDistance m).d peripheral.path.first peripheral.path.last=m.norm.len (h.val:G)

theorem excursion (m : Marking ev) [∀i,(N i).Normal] (a : Hole P N) (ne : a.effect≠1) (x : G) :
    Nonempty (Excursion m a x) := by
  obtain ⟨l,first,mem,ok⟩ := coset_approach m P x a.tag
  let y := l.path.last
  obtain ⟨h,word⟩ := a.rebase y mem
  have dest : a.effect*y=y*(h.val:G) := by rw [←word]; group
  have nontriv : h≠1 := by
    intro eq
    apply ne
    simpa [eq] using word.symm
  have diff : y≠a.effect*y := by
    intro eq
    apply ne
    exact mul_right_cancel (by simpa using eq.symm : a.effect*y=1*y)
  have mem' := carrier_translate a.effect mem
  rw [a.fixes] at mem'
  obtain ⟨p,p0,p1,pn,tag⟩ := unit_step m P y (a.effect*y) (some a.tag) diff ⟨mem,mem'⟩
  let r := (l.translate a.effect).reverse
  have skip := (l.avoids_translation a.effect a.tag ok)
  rw [a.fixes] at skip
  refine ⟨⟨l,p,r,first,p0,?_,?_,ok,TaggedArc.avoids_reverse _ _ skip,pn,tag,h,nontriv,?_⟩⟩
  · change (l.translate a.effect).reverse.path.first=p.path.last
    rw [TaggedArc.reverse_first,p1]; rfl
  · change (l.translate a.effect).reverse.path.last=a.effect*x
    rw [TaggedArc.reverse_last]; change a.effect*l.path.first = _; rw [first]
  · rw [p0,p1,dest]
    exact MullerSchupp.CenterGeometry.dist_offset m.norm _ _

theorem ordinary_sides (m : Marking ev) (P : I → Subgroup G) (x y : G) :
    ∃ s : List (TaggedArc m P), Chain x y s ∧ s.length=(wordDistance m).d x y ∧ ∀u,∀a∈s,a.avoids u := by
  obtain ⟨p,first,last,len⟩ := OrdinaryHyperbolicity.geodesic m x y
  have reach (i : Nat) (hi : i≤p.n) : ∃ s : List (TaggedArc m P),
      Chain p.first (p.v i) s ∧ s.length=i ∧ ∀u,∀a∈s,a.avoids u := by
    induction i with
    | zero => exact ⟨[],rfl,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨s,walk,size,quiet⟩ := ih (by omega)
      have one := p.iso i (i+1) (by omega) hi
      have ne : p.v i≠p.v (i+1) := by intro eq; rw [eq,(wordDistance m).refl] at one; omega
      obtain ⟨a,src,dst,_,tag⟩ := unit_step m P _ _ none ne (by change (wordDistance m).d _ _ ≤ 1; omega)
      refine ⟨s++[a],(chain_append _ _).mpr ⟨_,walk,src,dst⟩,by simp [size],?_⟩
      intro u b mem
      rcases List.mem_append.mp mem with h|h
      · exact quiet u b h
      · obtain rfl := List.mem_singleton.mp h
        intro j _; simp [tag]
  obtain ⟨s,w,n,q⟩ := reach p.n le_rfl
  exact ⟨s,first ▸ last ▸ w,n.trans len,q⟩

theorem shallow_conjugates [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i)
    (L : Nat) : ∃ B : Nat, ∀ {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
    ∀ a : Hole P N, a.effect≠1 → ∀x, (wordDistance m).d x (a.effect*x) ≤ L →
      ∃h : N a.i,h≠1 ∧ m.norm.len (h.val:G)≤B := by
  obtain ⟨B,small⟩ := isolated_side C Q hyp qc am (L+2)
  refine ⟨B,?_⟩
  intro N norm a ne x near
  let _ := norm
  obtain ⟨E⟩ := excursion m a ne x
  obtain ⟨road,paved,len,quiet⟩ := ordinary_sides m P x (a.effect*x)
  let return_ := E.incoming.reverse::(road++[E.outgoing.reverse])
  have detour : Chain E.peripheral.path.first E.peripheral.path.last return_ := by
    refine ⟨by simp [E.in_],(chain_append _ _).mpr ⟨a.effect*x,?_,?_,?_⟩⟩
    · simpa [E.from_] using paved
    · simp [E.to_]
    · simpa [Chain] using E.out_
  have avoids : ∀e∈return_,e.avoids a.tag := by
    intro e mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact E.incoming.avoids_reverse _ E.incoming_avoids
    · rcases List.mem_append.mp rest with h|h
      · exact quiet _ e h
      · obtain rfl := List.mem_singleton.mp h
        exact E.outgoing.avoids_reverse _ E.outgoing_avoids
  have tip := E.peripheral.step 0 (by rw [E.unit_]; decide)
  rw [E.tag_] at tip
  have bound := small a.tag E.peripheral.path.first E.peripheral.path.last tip.1
    (by simpa [Arc.last,E.unit_] using tip.2) return_ detour avoids (by simp [return_,len]; omega)
  obtain ⟨h,hne,actual⟩ := E.value
  exact ⟨h,hne,actual ▸ bound⟩

#print axioms shallow_conjugates
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
