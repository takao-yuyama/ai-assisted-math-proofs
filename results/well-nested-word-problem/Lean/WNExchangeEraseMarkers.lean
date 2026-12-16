import WNExchangePhysicalCut

/-! Erase the artificial identity markers after interchange and transport
the grammar record back to the actual signed-equation spelling. -/
namespace WellNestedWordProblem.Exchange.EraseMarkers
open WellNestedWordProblem.Exchange.Positions (overlay)
open WellNestedWordProblem.Exchange.Word (value overlay_append)
open WellNestedWordProblem.Exchange.Cells (markCell)
open WellNestedWordProblem.Exchange.PackedTree (packed_word fill)
open WellNestedWordProblem.MarkedExchange (pieces)
open WellNestedWordProblem.Exchange.PhysicalCut (Certificate)
variable {A K T U G : Type} [Group G]

omit [Group G] in
theorem map_overlay (f : T→U) (bits : List Bool) (u v : List T) :
    (overlay bits u v).map f=overlay bits (u.map f) (v.map f) := by
  induction bits generalizing u v with
  | nil => simp [overlay]
  | cons b bs ih =>
    cases u with
    | nil => simp [overlay,List.zip,List.zipWith]
    | cons x xs =>
      cases v with
      | nil => simp [overlay,List.zip,List.zipWith]
      | cons y ys =>
        cases b
        · simpa [overlay,List.zip,List.zipWith] using congrArg (List.cons (f x)) (ih xs ys)
        · simpa [overlay,List.zip,List.zipWith] using congrArg (List.cons (f y)) (ih xs ys)

theorem single (e : T→G) (mark : T) (one : e mark=1) (bits : List Bool) (u v : List T)
    (width : bits.length=(markCell mark u).length) :
    value e ((overlay bits (markCell mark u) (markCell mark v)).map Prod.fst)=value e (overlay bits.tail u v) := by
  rw [map_overlay]
  cases bits with
  | nil => simp [markCell] at width
  | cons b bs =>
    cases b <;> simp [markCell,overlay,List.zip,List.map_map,Function.comp_def,value,one]

theorem erase (e : T→G) (mark : T) (one : e mark=1) (keys : List K) (flags : K→List Bool) (u v : K→List T)
    (old : ∀j∈keys, (flags j).length=(markCell mark (u j)).length)
    (new : ∀j∈keys, (flags j).length=(markCell mark (v j)).length) :
    value e ((overlay (keys.flatMap flags) (keys.flatMap (fun j => markCell mark (u j)))
      (keys.flatMap (fun j => markCell mark (v j)))).map Prod.fst)=
    value e (overlay (keys.flatMap (fun j => (flags j).tail)) (keys.flatMap u) (keys.flatMap v)) := by
  induction keys with
  | nil => rfl
  | cons j js ih =>
    have ho := old j (by simp)
    have hn := new j (by simp)
    have tail (a : List T) (h : (flags j).length=(markCell mark a).length) : (flags j).tail.length=a.length := by
      simp [List.length_tail,h,markCell]
    simp only [List.flatMap_cons,overlay_append _ _ _ _ _ _ ho hn,
       overlay_append _ _ _ _ _ _ (tail _ ho) (tail _ hn),List.map_append,WellNestedWordProblem.Exchange.Word.value_append]
    rw [single e mark one _ _ _ ho,ih (fun k hk => old k (by simp [hk])) (fun k hk => new k (by simp [hk]))]

theorem raw {s m d : Nat} {I : Type} [Fintype I] {e : T→G} {mark : T} {ctx : WellNestedWordProblem.ThreeTree.Grammar.Context A}
    {literal : I→A→List T} {cells : I→Nat→List T} {tree : WellNestedWordProblem.Exchange.Minority.Tree d (Fin (s+1))}
    {keys : List (Fin (s+1)×Fin m)} {weight : I→ℝ} {bound : Nat}
    (r : Certificate e mark ctx literal cells tree keys weight bound) (one : e mark=1) (ne : (pieces ctx).afters≠[])
    (x : I) (hx : x∈r.event) (y : I) (hy : y∈r.event) :
    value e (overlay (keys.flatMap (fun j => (r.flags j).tail))
      (fill (literal x) (cells x) ctx) (fill (literal y) (cells y) ctx))=1 := by
  have full (a : I) : keys.flatMap (r.payload a)=fill (literal a) (cells a) ctx := by
    rw [List.flatMap_def,r.packed,packed_word _ _ _ ne]
  have h := r.exchanged x hx y hy
  rw [erase e mark one keys r.flags (r.payload x) (r.payload y) (r.widths x) (r.widths y),full x,full y] at h
  exact h

#print axioms raw
end WellNestedWordProblem.Exchange.EraseMarkers
