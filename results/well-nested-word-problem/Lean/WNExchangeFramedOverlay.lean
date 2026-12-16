import WNExchangeEraseMarkers
import WNExchangeWordFrames

/-! A packed interchange reads whole changed column cells. Its unmarked
exterior may vary with the column and is mixed by a single common suffix
of the mask. -/
namespace WellNestedWordProblem.Exchange.FramedOverlay
open WellNestedWordProblem.Exchange.Positions (overlay)
open WellNestedWordProblem.Exchange.Word (overlay_append overlay_fixed overlay_constant)
variable {K T : Type}

def frame (pre x post : K→List T) (k : K) := pre k ++ x k ++ post k

theorem choice (m : List Bool) (u v : List T) (b : Bool) (lo : m.length=u.length) (ln : m.length=v.length)
    (how : u=v ∨ ∀ t∈m,t=b) : overlay m u v=(if b then v else u) := by
  rcases how with eq | pure
  · subst v; rw [overlay_fixed m u lo]; cases b <;> rfl
  · have eq : m=List.replicate u.length b := List.eq_replicate_iff.mpr ⟨lo,pure⟩
    rw [eq,overlay_constant b u v (lo.symm.trans ln)]

theorem packet (ks : List K) (mask : K→List Bool) (before after_ old new : K→List T) (pick : K→Bool)
    (lo : ∀k∈ks,(mask k).length=(frame before old after_ k).length)
    (ln : ∀k∈ks,(mask k).length=(frame before new after_ k).length)
    (how : ∀k∈ks,old k=new k ∨ ∀t∈mask k,t=pick k) :
    overlay (ks.flatMap mask) (ks.flatMap (frame before old after_)) (ks.flatMap (frame before new after_)) =
      ks.flatMap (frame before (fun k => if pick k then new k else old k) after_) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have head := how k (by simp)
    have cut := choice (mask k) (frame before old after_ k) (frame before new after_ k) (pick k)
      (lo k (by simp)) (ln k (by simp)) (head.imp_left (fun eq => by simp [frame,eq]))
    simp only [List.flatMap_cons,overlay_append _ _ _ _ _ _ (lo k (by simp)) (ln k (by simp)),cut,
      ih (fun j h => lo j (by simp [h])) (fun j h => ln j (by simp [h])) (fun j h => how j (by simp [h]))]
    cases h : pick k <;> simp [frame,h]

/-- The last packet can end with a varying spelling of all the unexpanded
occurrences. Its post-interchange value depends on the two exterior words and
the fixed widths, independently of auxiliary data inside the chosen node. -/
theorem with_exterior (ks : List K) (last : K) (mask : K→List Bool) (before after_ old new : K→List T)
    (pick : K→Bool) (ext ext' : List T)
    (lo : ∀k∈ks,(mask k).length=(frame before old after_ k).length)
    (ln : ∀k∈ks,(mask k).length=(frame before new after_ k).length)
    (how : ∀k∈ks++[last],old k=new k ∨ ∀t∈mask k,t=pick k)
    (sz : (frame before old after_ last).length=(frame before new after_ last).length)
    (wide : (frame before old after_ last).length≤(mask last).length) :
    let n := (frame before old after_ last).length
    overlay ((ks++[last]).flatMap mask)
      ((ks++[last]).flatMap (frame before old after_)++ext)
      ((ks++[last]).flatMap (frame before new after_)++ext') =
      (ks++[last]).flatMap (frame before (fun k => if pick k then new k else old k) after_) ++
        overlay ((mask last).drop n) ext ext' := by
  intro n
  have h₁ : (ks.flatMap mask).length=(ks.flatMap (frame before old after_)).length := by
    simp only [List.length_flatMap]; exact congrArg List.sum (List.map_congr_left lo)
  have h₂ : (ks.flatMap mask).length=(ks.flatMap (frame before new after_)).length := by
    simp only [List.length_flatMap]; exact congrArg List.sum (List.map_congr_left ln)
  have take : ((mask last).take n).length=n := by simpa [List.length_take] using Nat.min_eq_left wide
  have eq := choice ((mask last).take n) (frame before old after_ last) (frame before new after_ last)
    (pick last) take (take.trans sz)
    ((how last (by simp)).imp (fun h => by simp [frame,h]) (fun h t ht => h t (List.mem_of_mem_take ht)))
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [overlay_append _ _ _ _ _ _ h₁ h₂,packet ks mask before after_ old new pick lo ln
    (fun k hk => how k (List.mem_append_left _ hk))]
  have splitM := (List.take_append_drop n (mask last)).symm
  conv_lhs => rhs; rw [splitM,overlay_append _ _ _ _ _ _ take (take.trans sz),eq]
  cases h : pick last <;> simp [frame,h]

#print axioms with_exterior
end WellNestedWordProblem.Exchange.FramedOverlay
