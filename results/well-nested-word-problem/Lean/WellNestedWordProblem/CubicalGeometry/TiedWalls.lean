import WellNestedWordProblem.CubicalGeometry.WallCenter
import WellNestedWordProblem.CubicalGeometry.OrbitVotes

/-! A secondary, order-sensitive vote resolves nesting among primary
ties. The zero-score walls can all flip independently. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

noncomputable def down (W:Finset (Set G)) (U:Set G) := by classical exact W.filter (fun V=>V⊆U)
theorem mem_down (W:Finset (Set G)) (U V:Set G) : V∈down W U ↔ V∈W ∧ V⊆U := by classical simp [down]

theorem down_mono (W:Finset (Set G)) {U V:Set G} (inc:U⊆V) : down W U⊆down W V := by
  intro A h
  obtain ⟨w,sm⟩ := (mem_down ..).mp h
  exact (mem_down ..).mpr ⟨w,sm.trans inc⟩

private theorem down_strict (W:Finset (Set G)) {U V:Set G} (inside:V∈W) (inc:U⊆V) (ne:U≠V) :
    (down W U).card<(down W V).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨down_mono W inc,?_⟩
  intro same
  have v : V∈down W U := same ▸ ((mem_down ..).mpr ⟨inside,Set.Subset.rfl⟩)
  exact ne (Set.Subset.antisymm inc ((mem_down ..).mp v).2)

noncomputable def balance (W:Finset (Set G)) (U:Set G) : Int := ((down W U).card:Int)-(down W Uᶜ).card

theorem balance_neg (W:Finset (Set G)) (U:Set G) : balance W Uᶜ= -balance W U := by simp [balance]

private theorem balance_mono (W:Finset (Set G)) {U V:Set G} (inc:U⊆V) : balance W U≤balance W V := by
  have pos := Finset.card_le_card (down_mono W inc)
  have neg := Finset.card_le_card (down_mono W (Set.compl_subset_compl.mpr inc))
  unfold balance; omega

private theorem balance_strict (W:Finset (Set G)) {U V:Set G} (mem:V∈W) (inc:U⊆V) (ne:U≠V) :
    balance W U<balance W V := by
  have pos := down_strict W mem inc ne
  have neg := Finset.card_le_card (down_mono W (Set.compl_subset_compl.mpr inc))
  unfold balance; omega

private theorem balance_bounds (W:Finset (Set G)) (U:Set G) :
    -(W.card:Int)≤balance W U ∧ balance W U≤W.card := by
  classical
  have one (V:Set G) : (down W V).card≤W.card := Finset.card_le_card (Finset.filter_subset ..)
  have p := one U; have q := one Uᶜ; unfold balance; omega

private theorem shift_order (g:G) (U V:Set G) : shifted g U⊆shifted g V ↔ U⊆V := by
  constructor
  · intro sub x hx
    have q : g*x∈shifted g U := by change g⁻¹*(g*x)∈U; simpa
    have h := sub q; change g⁻¹*(g*x)∈V at h; simpa using h
  · intro sub _ h; exact sub h

theorem down_shift (F:Subgroup G) [Fintype F] (disc:Discrete seeds) (h:F) (U:Set G) :
    let W := (finite_tied F disc).toFinset
    (down W (shifted h.val U)).card=(down W U).card := by
  classical
  dsimp only
  let W := (finite_tied F disc).toFinset
  have move (z:F) (V:Set G) : shifted z.val V∈W ↔ V∈W := by
    simp only [W,Set.Finite.mem_toFinset]; exact tied_shift F z V
  apply Finset.card_bij (fun V _=>shifted h.val⁻¹ V)
  · intro V hV
    obtain ⟨member,small⟩ := (mem_down ..).mp hV
    exact (mem_down ..).mpr ⟨(move h⁻¹ V).mpr member,by
      have inc := (shift_order h.val⁻¹ V (shifted h.val U)).mpr small
      simpa using inc⟩
  · intro A _ B _ eq; simpa using congrArg (shifted h.val) eq
  · intro V hv
    obtain ⟨member,small⟩ := (mem_down ..).mp hv
    exact ⟨shifted h.val V,(mem_down ..).mpr ⟨(move h _).mpr member,(shift_order h.val V U).mpr small⟩,shift_inv_shift ..⟩

noncomputable def combined (F:Subgroup G) [Fintype F] (W:Finset (Set G)) (U:Set G) :=
    ((W.card:Int)+1)*votes F U+balance W U

theorem signs (F:Subgroup G) [Fintype F] (W:Finset (Set G)) (U:Set G) :
    (0<votes F U→0<combined F W U) ∧ (votes F U<0→combined F W U<0) := by
  obtain ⟨l,r⟩ := balance_bounds W U
  have pos : (0:Int)≤(W.card:Int)+1 := by positivity
  constructor
  · intro hp; have h := mul_le_mul_of_nonneg_left (show (1:Int)≤votes F U by omega) pos
    unfold combined; nlinarith
  · intro hn; have h := mul_le_mul_of_nonneg_left (show votes F U≤(-1:Int) by omega) pos
    unfold combined; nlinarith

noncomputable def orbitRank (F:Subgroup G) [Fintype F] (disc:Discrete seeds) : Rank seeds := by
  classical
  let W := (finite_tied F disc).toFinset
  have zero {U:Set G} (z:combined F W U=0) : votes F U=0 := by
    have h := signs F W U; rcases lt_trichotomy (votes F U) 0 with n|p|t <;> first | exact p | exact False.elim ((h.2 n).ne z) | exact False.elim ((h.1 t).ne z.symm)
  refine ⟨combined F W,?_,?_,?_,?_,?_⟩
  · intro U; simp [combined,votes_neg,balance_neg,add_comm]
  · intro U V inc
    exact add_le_add (mul_le_mul_of_nonneg_left (votes_mono F inc) (by positivity)) (balance_mono W inc)
  · intro U V wu wv zu zv inc
    have p := zero zu; have q := zero zv
    have mem : V∈W := (finite_tied F disc).mem_toFinset.mpr ⟨wv,q⟩
    by_contra ne
    have lt := balance_strict W mem inc ne
    simp [combined,p] at zu; simp [combined,q] at zv; omega
  · apply (finite_tied F disc).subset
    rintro U ⟨w,z⟩; exact ⟨w,zero z⟩
  · apply (finite_active F disc).subset
    rintro U ⟨w,one,bad⟩
    by_contra no
    exact (not_lt_of_ge bad) ((signs F W U).1 ((absent_constant F w no).1 one))

theorem rank_shift (F:Subgroup G) [Fintype F] (disc:Discrete seeds) (h:F) (U:Set G) :
    (orbitRank F disc).score (shifted h.val U)=(orbitRank F disc).score U := by
  change combined _ _ _=combined _ _ _
  simp only [combined,votes_shift,balance,←shifted_compl]
  rw [down_shift F disc h U,down_shift F disc h Uᶜ]

#print axioms orbitRank
#print axioms rank_shift
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
