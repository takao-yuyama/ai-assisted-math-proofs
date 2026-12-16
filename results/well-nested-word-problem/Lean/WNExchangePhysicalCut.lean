import WNExchangePackedGrid

/-! Extract the heavy interchangeable family from actual terminal spellings
of an expanded signed equation. The word-length parameter counts unmarked
letters; exactly one identity marker is added at each physical grid cell. -/
namespace WellNestedWordProblem.Exchange.PhysicalCut
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.PackedTree WellNestedWordProblem.Exchange.Word
open WellNestedWordProblem.ThreeTree.Grammar (Context holes)
open WellNestedWordProblem.MarkedExchange (pieces slots)
variable {T A G : Type} [Group G]

omit [Group G] in
theorem marked_length {K : Type} (mark : T) (keys : List K) (data : K→List T) :
    (keys.flatMap (fun k => markCell mark (data k))).length=keys.length+(keys.flatMap data).length := by
  induction keys with
  | nil => rfl
  | cons j js ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,markCell,List.length_map] at ih ⊢; omega

structure Certificate {s m d : Nat} {I : Type} [Fintype I]
    (e : T→G) (mark : T) (ctx : Context A) (literal : I→A→List T) (cells : I→Nat→List T)
    (tree : Tree d (Fin (s+1))) (keys : List (Fin (s+1) × Fin m)) (weight : I→ℝ) (bound : Nat) where
  payload : I→Fin (s+1)×Fin m→List T
  packed : ∀ x, keys.map (payload x)=pack (literal x) (cells x) (pieces ctx)
  event : Finset I
  flags : Fin (s+1) × Fin m → List Bool
  column : Fin m
  children : Fin d → Tree d (Fin (s+1))
  selected : Finset (Fin d)
  side : Bool
  nonempty : event.Nonempty
  mass : (∑ x, weight x) ≤ (bound:ℝ)*(∑x∈event,weight x)
  widths : ∀ x j, j∈keys → (flags j).length=(markCell mark (payload x j)).length
  purity : ∀ r, ∃ b, ∀ z∈flags (r,column), z=b
  inside : Within (.node children) tree
  present : 0<selected.card
  drop : 2*selected.card<d+1
  on : ∀ j∈selected, ∀ r, Within (.leaf r) (children j) → ∀ z∈flags (r,column), z=side
  off : ∀ j∉selected, ∀ r, Within (.leaf r) (children j) → ∀ z∈flags (r,column), z=(!side)
  exchanged : ∀ x∈event, ∀ y∈event, value e ((WellNestedWordProblem.Exchange.Positions.overlay (keys.flatMap flags)
    (keys.flatMap (fun k => markCell mark (payload x k))) (keys.flatMap (fun k => markCell mark (payload y k)))).map Prod.fst)=1

theorem from_words [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w=1}) :
    ∃ k B D : Nat, 0<k ∧ 0<B ∧ ∀ {s m n d : Nat} (tree : Tree d (Fin (s+1))),
    (∀ r, Within (.leaf r) tree) →
    ∀ (order : Fin (s+1)→List (Fin m)), (∀ r, (order r).Perm (List.finRange m)) →
    2*k<s+1 → 2*B*(2*k*(s+1))<(s+1)*m → 2*(2*k*(s+1))<(s+1)*m → 2≤(s+1)*m →
    ∀ (I A : Type) [Fintype I] (ctx : Context A) (literal : I→A→List T) (cells : I→Nat→List T)
    (weight : I→ℝ), (∀ x,0≤weight x) → 0<∑x,weight x →
    (holes ctx).length=(s+1)*m → (∀ x y a,(literal x a).length=(literal y a).length) →
    (∀ x y j,(cells x j).length=(cells y j).length) →
    (∀ x,(fill (literal x) (cells x) ctx).length=n) → (∀ x,value e (fill (literal x) (cells x) ctx)=1) →
    let N := (s+1)*m+n
    Nonempty (Certificate e mark ctx literal cells tree (route (List.finRange (s+1)) order) weight
      (D*((N+1)*((k+1)*(((k+1)*((N+1)*(N+1))+1)^k))))) := by
  obtain ⟨k,B,D,hk,hB,grammar⟩ := WellNestedWordProblem.Exchange.Focused.focused wn
  refine ⟨k,B,D,hk,hB,?_⟩
  intro s m n d t visits order perms rows lo hi total I A _ ctx literal cells weight pos prob count widths sizes lens null N
  let keys := route (List.finRange (s+1)) order
  have length : keys.length=(s+1)*m := by
    simpa [keys] using route_length (List.finRange (s+1)) order m (fun r => (perms r).length_eq.trans List.length_finRange)
  have nd : keys.Nodup := route_nodup _ order (List.nodup_finRange _) (fun r _ => (perms r).nodup_iff.mpr (List.nodup_finRange _))
  have ne : keys≠[] := fun eq => by
    have h : 0=(s+1)*m := by simpa only [eq,List.length_nil] using length
    omega
  obtain ⟨data,packed,same,values⟩ := WellNestedWordProblem.Exchange.PackedGrid.prepare keys nd ne ctx (count.trans length.symm) e mark one
    literal cells widths sizes
  have nontrivial : (pieces ctx).afters ≠ [] := by
    intro h
    have h' : (holes ctx).length=0 := by rw [←slots,h]; rfl
    omega
  have llen (x : I) : (keys.flatMap (fun k => markCell mark (data x k))).length=N := by
    rw [marked_length,length,List.flatMap_def,packed,packed_word _ _ _ nontrivial,lens]
  obtain ⟨E,flags,c,f,J,b,hn,mass,fl,pure,path,pres,drop,on,off,exchanged⟩ := grammar t visits order perms rows lo hi total I
    mark data weight pos prob same llen (fun x => (values x).trans (null x))
  exact ⟨⟨data,packed,E,flags,c,f,J,b,hn,mass,fl,pure,path,pres,drop,on,off,exchanged⟩⟩

#print axioms from_words
end WellNestedWordProblem.Exchange.PhysicalCut
