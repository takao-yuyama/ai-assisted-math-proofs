import Marsh.PushMass
import Marsh.GridFork

/-! Choose the concrete heavy or upper edge of a successful Aho tree, using
its measured retained sets and its actual labelled long-return rows. -/
namespace Marsh.ActualSampling
open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ConcreteSupports Marsh.GrammarCutTree
open Marsh.ReturnForks Marsh.ReturnRadial Marsh.MarkedGap Marsh.PushMass
open Filter Set
open scoped Topology BigOperators
universe u v z
variable {N : Type u} {F : Type v} {T : Type z} {G : Grammar N F T}

noncomputable def massAt (g : GridWord) (h : ℕ) (p : Located G) : ℝ :=
  ((kept g.size (support p h)).card : ℝ)/g.size

theorem mass_nonneg (g : GridWord) (h : ℕ) (p : Located G) : 0 ≤ massAt g h p :=
  div_nonneg (Nat.cast_nonneg _) g.size_pos.le

theorem mass_le_one (g : GridWord) (h : ℕ) (p : Located G) : massAt g h p ≤ 1 := by
  classical
  apply (div_le_one g.size_pos).mpr
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun x => x ∈ support p h) (Finset.range g.size))).trans_eq (Finset.card_range _)

structure Aligned (g : GridWord) (p : Located G) : Prop where
  bound : p.1+p.2.word.length ≤ g.size
  within : ∀ j ∈ pieces p, j.1+j.2.word.length ≤ g.size
  same : ∀ j ∈ pieces p, ∀ k ∈ pieces p, j.2.label=k.2.label →
    g.point (j.1+j.2.word.length)-g.point j.1 = g.point (k.1+k.2.word.length)-g.point k.1

theorem vertex_aligned {start : N} {word : List T} (d : Tree G start [] word) {g : GridWord}
    {letter : T → Plane} (read : Reads g letter word)
    (sound : ∀ w, Derives G start [] w → displacement letter w = 0) (i : Vertex d) :
    Aligned g (pos d i) := by
  obtain ⟨O,atPos⟩ := Marsh.MarkedNeutrality.get_occurrence d read i
  rw [← atPos]
  have bd : O.left.length + O.word.length ≤ g.size := (O.read.factor _ _ _ rfl).1
  refine ⟨bd,fun j hj => (piece_inside hj).2.1.trans bd,?_⟩
  intro j hj k hk hlabel
  obtain ⟨_,_,_,_,hmark,_⟩ := slot_factor (p:=j.2) (j:=j.1) hj
  obtain ⟨_,_,_,_,kmark,_⟩ := slot_factor (p:=k.2) (j:=k.1) hk
  rw [(O.slot_reads hj).2.2,(O.slot_reads hk).2.2]
  exact O.tree.same_return_displacement letter O.outside sound hmark kmark hlabel

def SideControl (g : GridWord) (p : Located G) (h : ℕ) (μ : ℝ) : Prop :=
  ∀ j ∈ children p h, support j h = support p h ∩ body j →
    (massAt g h j ≤ massAt g h p/2 → massAt g h j ≤ μ) ∧
    (massAt g h p/2 < massAt g h j → massAt g h p-massAt g h j ≤ μ)

def Easy (g : GridWord) (h : ℕ) (p : Located G) (μ : ℝ) : Prop :=
  ∃ y ∈ children p h, massAt g h p-massAt g h y ≤ μ

structure Hard [Fintype N] (g : GridWord) (h : ℕ) (p : Located G) (μ : ℝ) where
  upper : Located G
  child : upper ∈ children p h
  rows : N → GridReturns g h
  light : ∀ B, ∀ i ∈ (rows B).row.index, (rows B).row.retained i ≤ μ
  split : massAt g h p-massAt g h upper = ∑ B, (rows B).row.total

theorem concrete_cases [Fintype N] (p : Located G) (g : GridWord) (h : ℕ) (μ : ℝ) (μpos : 0 ≤ μ)
    (nonleaf : ∃ j, j ∈ children p h) (aligned : ∀ j ∈ children p h, Aligned g j)
    (control : SideControl g p h μ) : Easy g h p μ ∨ Nonempty (Hard g h p μ) := by
  classical
  obtain ⟨o,⟨a,σ,w,tree⟩⟩ := p
  cases tree with
  | finish _ | pop _ _ => simp [children,nextAt] at nonleaf
  | pass hr c =>
    left; exact ⟨located o c,by simp [children,nextAt],by change massAt g h (located o c)-massAt g h (located o c) ≤ μ; simpa using μpos⟩
  | @branch a b c σ u v hr l r =>
    let par := located o (.branch hr l r)
    let left := located o l
    let right := located (o+u.length) r
    have lc : left ∈ children par h := by exact List.mem_cons_self
    have rc : right ∈ children par h := by exact List.mem_cons_of_mem _ List.mem_cons_self
    have hs := (control left lc ((branch_split hr l r o).support_left h))
    have split : massAt g h par = massAt g h left+massAt g h right := by
      dsimp [par,left,right,massAt]
      rw [branch_count,Nat.cast_add,add_div]
    left
    by_cases big : massAt g h par/2 < massAt g h left
    · exact ⟨left,lc,hs.2 big⟩
    · have small := hs.1 (le_of_not_gt big)
      exact ⟨right,rc,by change massAt g h par-massAt g h right ≤ μ; linarith⟩
  | push hr c =>
    let par := located o (.push hr c)
    let mid := located o c
    have up : mid ∈ children par h := List.mem_cons_self
    have edge {j : Located G} (hj : j ∈ longSlots mid h) : j ∈ children par h := by
      obtain ⟨hp,hl⟩ := long_mem.mp hj
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hp,by simpa using hl⟩)
    have ctl {j : Located G} (hj : j ∈ longSlots mid h) := control j (edge hj)
      (push_lower_eq_inter hr c o h ⟨j,(long_mem.mp hj).1⟩)
    by_cases big : ∃ j ∈ longSlots mid h, massAt g h par/2 < massAt g h j
    · obtain ⟨j,hj,hheavy⟩ := big
      exact Or.inl ⟨j,edge hj,(ctl hj).2 hheavy⟩
    · push Not at big
      let A := aligned mid up
      right
      exact ⟨⟨mid,up,fun B => gridRow g mid h B A.within A.same,
        fun B => gridRow_light g mid h B A.within A.same μ (fun j hj => (ctl hj).1 (big j hj)),
        push_grid_totals hr c g o h A.within A.same⟩⟩

noncomputable def allowance (tol η : ℝ) : ℝ :=
  if 2*η ≤ tol then (8/Marsh.RadialFork.frequency)*(2*η) else 1

theorem allowance_nonneg (tol : ℝ) {η : ℝ} (hη : 0 ≤ η) : 0 ≤ allowance tol η := by
  unfold allowance; split <;> positivity

theorem allowance_vanishes {tol : ℝ} (pos : 0 < tol) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => allowance tol (η n)) atTop (𝓝 0) := by
  have twice : Tendsto (fun n => 2*η n) atTop (𝓝 0) := by simpa using hη.const_mul 2
  apply Filter.Tendsto.congr' (f₁ := fun n => (8/Marsh.RadialFork.frequency)*(2*η n))
  · filter_upwards [twice.eventually_lt_const pos] with n hn
    simp [allowance,hn.le]
  · simpa using twice.const_mul (8/Marsh.RadialFork.frequency)

theorem mass_as_tree {start : N} {word : List T} (d : Tree G start [] word) {g : GridWord}
    (sameSize : word.length = g.size) (positive : 0 < word.length) (h : ℕ) (i : Vertex d) :
    (concreteTree d positive h).mass i = massAt g h (pos d i) := by
  change ((kept word.length _).card : ℝ)/word.length = _
  rw [sameSize]; rfl

theorem retained_inter {n : ℕ} {p j : Located G} {h : ℕ}
    (eq : support j h = support p h ∩ body j) :
    kept n (support j h) = kept n (support p h) ∩ Finset.Ico j.1 (j.1+j.2.word.length) := by
  classical
  rw [eq]
  ext x
  simp [kept,body,and_assoc]

theorem sides_of_neutral {start : N} {word : List T} (d : Tree G start [] word) (g : GridWord)
    (word_pos : 0 < word.length) (h : ℕ) {radius : ℝ → ℝ} {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (W : Marsh.GridFork.Window Q L) (hr : ∀ t, 1 ≤ radius t) (period : Function.Periodic radius 1)
    (radial_lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |radius b-radius a| ≤ Q*(b-a))
    (curve_lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      ‖EqualChordMass.radial (2*Real.pi) radius b-EqualChordMass.radial (2*Real.pi) radius a‖ ≤ L*(b-a))
    (aligned : ∀ k : Vertex d, Aligned g (pos d k)) (η : ℝ)
    (neutral : ∀ k : Vertex d, ‖Marsh.GridFork.value g (EqualChordMass.radial (2*Real.pi) radius)
      (kept g.size (support (pos d k) h))‖ ≤ η) (i : Vertex d)
    (near : 1-massAt g h (pos d i) < W.time) : SideControl g (pos d i) h (allowance W.tolerance η) := by
  classical
  intro j hj hsupport
  by_cases small : 2*η ≤ W.tolerance
  · obtain ⟨k,hk,edge⟩ := child_vertex d word_pos i hj
    have hη := neutral k
    rw [hk] at hη
    have eq := retained_inter (n:=g.size) hsupport
    rw [eq] at hη
    have bnd := (aligned k).bound
    rw [hk] at bnd
    let C := kept g.size (support (pos d i) h)
    have sub : C ⊆ Finset.range g.size := Finset.filter_subset _ _
    have est := Marsh.GridFork.interval_or_complement g C sub j.1 (j.1+j.2.word.length) (by omega) bnd
      hr period hQ hL W radial_lip curve_lip near.le small (neutral i) hη
    have nonneg := (norm_nonneg _).trans (neutral i)
    have gain : 0 ≤ (8/Marsh.RadialFork.frequency) := by positivity
    simp only [allowance,ite_eq_left small]
    have hjm : massAt g h j = Marsh.GridFork.mass g (C ∩ Finset.Ico j.1 (j.1+j.2.word.length)) := by
      unfold massAt; rw [eq]; rfl
    rw [hjm]
    exact ⟨fun light => (est.1 light).trans (mul_le_mul_of_nonneg_left (by linarith) gain),est.2⟩
  · simp only [allowance,ite_eq_right small]
    exact ⟨fun _ => mass_le_one g h j,fun _ => (sub_le_self _ (mass_nonneg g h j)).trans (mass_le_one ..)⟩

def HasRows [Fintype N] {X : Type*} (D : CutTree X) (i : X) (μ : ℝ) (g : GridWord) (h : ℕ)
    (p : LightPush D i N μ) : Prop := ∀ B, ∃ R : GridReturns g h, p.returns B = R.row

theorem classify_vertex [Fintype N] {start : N} {w : List T} (d : Tree G start [] w) (hw : 0 < w.length)
    (g : GridWord) (sameSize : w.length = g.size) (h : ℕ) (μ : ℝ) (μpos : 0 ≤ μ)
    (aligned : ∀ i : Vertex d, Aligned g (pos d i)) (i : Vertex d)
    (nl : ¬(concreteTree d hw h).Leaf i) (sides : SideControl g (pos d i) h μ) :
    (∃ j, (concreteTree d hw h).Child i j ∧ (concreteTree d hw h).mass i - (concreteTree d hw h).mass j ≤ μ) ∨
    ∃ p : LightPush (concreteTree d hw h) i N μ, HasRows (concreteTree d hw h) i μ g h p := by
  classical
  have nonempty : ∃ j, j ∈ children (pos d i) h := by
    by_contra! no
    exact nl (fun j hj => no _ hj)
  have good {j} (hj : j ∈ children (pos d i) h) : Aligned g j := by
    obtain ⟨k,rfl,_⟩ := child_vertex d hw i hj
    exact aligned k
  rcases concrete_cases _ g h μ μpos nonempty (fun _ => good) sides with easy | hhard
  · obtain ⟨j,hj,drop⟩ := easy
    obtain ⟨k,rfl,edge⟩ := child_vertex d hw i hj
    exact Or.inl ⟨k,edge,by simpa only [mass_as_tree d sameSize] using drop⟩
  · let hard := Classical.choice hhard
    obtain ⟨k,hk,edge⟩ := child_vertex d hw i hard.child
    let p : LightPush (concreteTree d hw h) i N μ := {
      upper := k
      child := edge
      returns := fun B => (hard.rows B).row
      light := hard.light
      split := by rw [mass_as_tree d sameSize,mass_as_tree d sameSize,hk]; exact hard.split
    }
    exact Or.inr ⟨p,fun B => ⟨hard.rows B,rfl⟩⟩

/-- Every vertex can be chosen on a single actual ancestor chain for all
target times. The hypothesis is a family of successful derivations of rounded
words on one fixed admissible curve, together with ordinary Aho soundness. -/
theorem sample_actual_trees [Fintype N] [Finite F] [Finite T] {start : N}
    (A : Marsh.ReturnGap.RadialWords) (letter : T → Plane) (unit : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start [] w → displacement letter w = 0)
    (M : ℕ) (finish_cap : ∀ a v, G (.finish a v) → v.length ≤ M)
    (word : ℕ → List T) (d : ∀ n, Tree G start [] (word n))
    (read : ∀ n, Reads (A.grid n) letter (word n))
    {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) (W : Marsh.GridFork.Window Q L)
    (hr : ∀ t, 1 ≤ A.radius t) (period : Function.Periodic A.radius 1)
    (rlip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |A.radius b-A.radius a| ≤ Q*(b-a))
    (blip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      ‖EqualChordMass.radial (2*Real.pi) A.radius b-EqualChordMass.radial (2*Real.pi) A.radius a‖ ≤ L*(b-a)) :
    let D := fun n => concreteTree (d n) ((read n).length ▸ (A.grid n).positive) (A.cutoff n)
    ∃ f : (n : ℕ) → Icc (0:ℝ) W.time → Vertex (d n),
      (∀ n s t, s ≤ t → (D n).Below (f n s) (f n t)) ∧
      TendstoUniformly (fun n t => (D n).loss (f n t)) (fun t => t.val) atTop := by
  classical
  let hw (n : ℕ) : 0 < (word n).length := (read n).length ▸ (A.grid n).positive
  let D := fun n => concreteTree (d n) (hw n) (A.cutoff n)
  obtain ⟨η,tiny,neutral⟩ := Marsh.MarkedNeutrality.grammar_tree_neutrality A letter unit sound word d read
  let μ := fun n => allowance W.tolerance (η n)
  have μnonneg (n : ℕ) : 0 ≤ μ n := allowance_nonneg _ ((norm_nonneg _).trans (neutral n (D n).root))
  let budget := fun n => ((M : ℝ)+(A.cutoff n))/(A.grid n).size
  have budget_vanish : Tendsto budget atTop (𝓝 0) := by
    have Msmall : Tendsto (fun n => (M : ℝ)/(A.grid n).size) atTop (𝓝 0) := tendsto_const_nhds.div_atTop A.grow
    simpa [budget,add_div] using Msmall.add A.cut_fraction
  have leafbound (n) (i : Vertex (d n)) (leaf : (D n).Leaf i) : (D n).mass i ≤ budget n := by
    have est := concrete_leaf_mass (d n) (hw n) (A.cutoff n) M finish_cap i leaf
    refine est.trans ?_
    dsimp [budget]
    rw [(read n).length]
    apply div_le_div_of_nonneg_right _ (A.grid n).size_pos.le
    exact_mod_cast (show max M (A.cutoff n) ≤ M + A.cutoff n by omega)
  let pick (n) (i : Vertex (d n)) : Option (LightPush (D n) i N (μ n)) :=
    if z : ∃ p : LightPush (D n) i N (μ n), HasRows (D n) i (μ n) (A.grid n) (A.cutoff n) p
      then some z.choose else none
  have realRows n i p (hp : pick n i = some p) : HasRows (D n) i (μ n) (A.grid n) (A.cutoff n) p := by
    dsimp only [pick] at hp
    split at hp
    next good => cases hp; exact good.choose_spec
    next => contradiction
  have easy n i (near : (D n).loss i < W.time) (nl : ¬(D n).Leaf i) (none : pick n i = none) :
      ∃ j, (D n).Child i j ∧ (D n).mass i-(D n).mass j ≤ μ n := by
    have align := vertex_aligned (d n) (read n) sound
    have near' : 1-massAt (A.grid n) (A.cutoff n) (pos (d n) i) < W.time := by
      simpa only [CutTree.loss,D,mass_as_tree (d n) (read n).length] using near
    have small (k : Vertex (d n)) : ‖Marsh.GridFork.value (A.grid n) (EqualChordMass.radial (2*Real.pi) A.radius)
        (kept (A.grid n).size (support (pos (d n) k) (A.cutoff n)))‖ ≤ η n := by
      simpa only [Marsh.GridFork.value,(read n).length] using neutral n k
    have sides := sides_of_neutral (d n) (A.grid n) (hw n) (A.cutoff n) hQ hL W hr period rlip blip align (η n) small i near'
    rcases classify_vertex (d n) (hw n) (A.grid n) (read n).length (A.cutoff n) (μ n) (μnonneg n) align i nl sides with e | h
    · exact e
    · simp [pick] at none
      obtain ⟨p,hp⟩ := h
      exact (none p hp).elim
  obtain ⟨_,_,_,f,ordered,_,limit⟩ := sample_grid_return_forks (Label:=N) D A.grid A.cut_grow
    A.pieces A.positive A.scale_pos A.error_nonneg A.lip A.fits (by linarith [W.time_le] : W.time < 1)
    budget_vanish (allowance_vanishes W.tolerance_pos tiny) μnonneg leafbound pick easy realRows
  exact ⟨f,ordered,limit⟩

#print axioms sides_of_neutral
#print axioms classify_vertex
#print axioms sample_actual_trees

#print axioms vertex_aligned
#print axioms concrete_cases

end Marsh.ActualSampling
