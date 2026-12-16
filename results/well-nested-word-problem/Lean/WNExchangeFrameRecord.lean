import WNExchangeFramedOverlay

/-! Apply the same concrete grammar mask to two accepted framed grid words.
After deleting its identity markers, the result has a whole-row spelling
followed by the mixed exterior with an explicitly known mask. -/
namespace WellNestedWordProblem.Exchange.FrameRecord
open WellNestedWordProblem.Exchange.FramedOverlay WellNestedWordProblem.Exchange.EraseMarkers WellNestedWordProblem.Exchange.Positions WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Cells
variable {K T G : Type} [Group G] [DecidableEq K]

def payload (last : K) (pre old post : K→List T) (ext : List T) (k : K) :=
  frame pre old post k ++ if k=last then ext else []

omit [Group G] in
theorem assembled (ks : List K) (last : K) (fresh : last∉ks) (pre old post : K→List T) (ext : List T) :
    (ks++[last]).flatMap (payload last pre old post ext) =
    (ks++[last]).flatMap (frame pre old post) ++ ext := by
  have same : ks.flatMap (payload last pre old post ext)=ks.flatMap (frame pre old post) := by
    apply List.flatMap_congr
    intro k hk
    simp [payload,show k≠last from fun eq => fresh (eq ▸ hk)]
  simp [List.flatMap_append,same,payload,List.append_assoc]

theorem received (e : T→G) (mark : T) (one : e mark=1) (ks : List K) (last : K) (fresh : last∉ks)
    (pre post old new : K→List T) (ext ext' : List T) (flags : K→List Bool) (pick : K→Bool)
    (old_width : ∀k∈ks++[last],(flags k).length=(markCell mark (payload last pre old post ext k)).length)
    (new_width : ∀k∈ks++[last],(flags k).length=(markCell mark (payload last pre new post ext' k)).length)
    (cell_width : (old last).length=(new last).length)
    (agree : ∀k∈ks++[last],old k=new k ∨ ∀t∈flags k,t=pick k)
    (ok : value e ((overlay ((ks++[last]).flatMap flags)
        ((ks++[last]).flatMap (fun k => markCell mark (payload last pre old post ext k)))
        ((ks++[last]).flatMap (fun k => markCell mark (payload last pre new post ext' k)))).map Prod.fst)=1) :
    value e ((ks++[last]).flatMap (frame pre (fun k => if pick k then new k else old k) post)) *
      value e (overlay ((flags last).tail.drop (frame pre old post last).length) ext ext')=1 := by
  let bits (k : K) := (flags k).tail
  have widths (f : K→List T) (ex : List T)
      (h : ∀k∈ks++[last],(flags k).length=(markCell mark (payload last pre f post ex k)).length) :
      ∀ k∈ks++[last],(bits k).length=(payload last pre f post ex k).length := by
    intro k hk; simp [bits,List.length_tail,h k hk,markCell]
  have lo := widths old ext old_width
  have ln := widths new ext' new_width
  have head (k : K) (hk : k∈ks) : k≠last := fun eq => fresh (eq ▸ hk)
  have shorter (k : K) (hk : k∈ks) :
      (bits k).length=(frame pre old post k).length ∧ (bits k).length=(frame pre new post k).length := by
    simpa [payload,head k hk] using And.intro (lo k (List.mem_append_left _ hk)) (ln k (List.mem_append_left _ hk))
  have choice (k : K) (hk : k∈ks++[last]) : old k=new k ∨ ∀t∈bits k,t=pick k :=
    (agree k hk).imp_right (fun h t ht => h t (List.mem_of_mem_tail ht))
  have size : (frame pre old post last).length=(frame pre new post last).length := by simp [frame,cell_width]
  have wide : (frame pre old post last).length≤(bits last).length := by
    rw [lo last (by simp)]; simp [payload]
  rw [erase e mark one _ _ _ _ old_width new_width,assembled _ _ fresh,assembled _ _ fresh] at ok
  rw [with_exterior ks last bits pre post old new pick ext ext' (fun k h => (shorter k h).1)
    (fun k h => (shorter k h).2) choice size wide,value_append] at ok
  exact ok

#print axioms received
end WellNestedWordProblem.Exchange.FrameRecord
