import GroupTree
import ParentCosets

/-! Finite-index removal of stabilizers using a finite equivariant covering of
a tree. A parallel section is uniquely determined by its value at the root.
The stabilizer of one section already acts freely at every vertex. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V F : Type} [GroupLaw G] {t : Rooted V}

structure Bundle (a : Action G V t) (F : Type) where
  move : G → V → F → F
  move_one : ∀ v x, move 𝟙 v x=x
  move_mul : ∀ g h v x, move (g ⋆ h) v x = move g (a.act h v) (move h v x)
  across : V → V → F → F
  back : ∀ {v w}, t.Adj v w → ∀ x, across w v (across v w x)=x
  natural : ∀ g {v w}, t.Adj v w → ∀ x,
    move g w (across v w x)=across (a.act g v) (a.act g w) (move g v x)
  free : ∀ g v x, a.act g v=v → move g v x=x → g=𝟙

variable {a : Action G V t} (b : Bundle a F)

theorem Rooted.Adj.symm {v w} (h : t.Adj v w) : t.Adj w v := Or.symm h

noncomputable def extend (x : F) (v : V) : F := by
  classical
  exact if h : v=t.root then x else b.across (t.parent v) v (extend x (t.parent v))
termination_by t.height v
decreasing_by have := t.lower v h; omega

@[simp] theorem extend_root (x : F) : extend b x t.root = x := by
  rw [extend]; simp

theorem extend_edge (x : F) {v w} (adj : t.Adj v w) : extend b x w=b.across v w (extend b x v) := by
  rcases adj with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
  · have val : extend b x v = b.across (t.parent v) v (extend b x (t.parent v)) := by
      rw [extend]; simp [hv]
    rw [val]
    exact (b.back (v := t.parent v) (w := v) (Or.inr ⟨hv,rfl⟩) _).symm
  · rw [extend]
    simp [hw]

def Parallel (s : V → F) := ∀ v w, t.Adj v w → s w=b.across v w (s v)

theorem unique_section (s : V → F) (parallel : Parallel b s) (v : V) : s v=extend b (s t.root) v := by
  classical
  by_cases h : v=t.root
  · subst v; simp
  · have edge := parallel (t.parent v) v (Or.inr ⟨h,rfl⟩)
    rw [extend]
    simp only [dite_eq_right h]
    exact edge.trans (congrArg (b.across (t.parent v) v) (unique_section s parallel (t.parent v)))
termination_by t.height v
decreasing_by have := t.lower v h; omega

theorem undo (a : Action G V t) (g : G) (v : V) : a.act g (a.act (ι g) v)=v := by
  rw [← a.mul,GroupLaw.mul_inv,a.unit]

def translate (g : G) (s : V → F) (v : V) := b.move g (a.act (ι g) v) (s (a.act (ι g) v))

theorem translate_action (g : G) (s : V → F) (v : V) :
    translate b g s (a.act g v)=b.move g v (s v) := by
  simp only [translate,← a.mul,GroupLaw.inv_mul,a.unit]

theorem translate_parallel (g : G) {s : V → F} (hs : Parallel b s) : Parallel b (translate b g s) := by
  intro v w hw
  have edge := a.edge (ι g) hw
  unfold translate
  rw [hs _ _ edge,b.natural g edge,undo,undo]

theorem translate_one (s : V → F) : translate b 𝟙 s=s := by
  funext v
  have inv : ι (𝟙 : G)=𝟙 := (PathGrowth.inv_unique (GroupLaw.one_mul 𝟙)).symm
  simp [translate,inv,a.unit,b.move_one]

theorem translate_mul (g h : G) (s : V → F) :
    translate b (g ⋆ h) s=translate b g (translate b h s) := by
  funext v
  simp only [translate,MullerSchupp.PathGrowth.inv_product,a.mul,b.move_mul,undo]

noncomputable def colors (g : G) (x : F) : F := translate b g (extend b x) t.root

theorem colors_one (x : F) : colors b 𝟙 x=x := by simp [colors,translate_one]
theorem global (g : G) (x : F) : translate b g (extend b x)=extend b (colors b g x) :=
  funext (unique_section b _ (translate_parallel b g (fun _ _ e => extend_edge b x e)))

theorem colors_mul (g h : G) (x : F) : colors b (g ⋆ h) x=colors b g (colors b h x) := by
  unfold colors
  rw [translate_mul,global b h x,extend_root]

noncomputable def stab (x : F) : MullerSchupp.ParentCosets.Subgroup G where
  mem g := colors b g x=x
  one := colors_one b x
  mul := by intro g h hg hh; rw [colors_mul,hh,hg]
  inv := by
    intro g hg
    have h := congrArg (colors b (ι g)) hg
    rw [← colors_mul,GroupLaw.inv_mul,colors_one] at h
    exact h.symm

theorem stab_free (x : F) {g : G} (hg : (stab b x).mem g) {v : V} (fixes : a.act g v=v) : g=𝟙 := by
  apply b.free g v (extend b x v) fixes
  have main := congrFun (global b g x) (a.act g v)
  rw [translate_action,show colors b g x=x from hg,fixes] at main
  exact main

theorem finite_stab (x : F) (fs : List F) (all : ∀ y, y ∈ fs) :
    ∃ rs : List G, ∀ g, ∃ r ∈ rs, ∃ k, (stab b x).mem k ∧ g=k ⋆ r := by
  classical
  let image := fun y => ∃ r : G, colors b (ι r) x=y
  let rep (y : F) := if h : image y then Classical.choose h else 𝟙
  have repval (g : G) : colors b (ι (rep (colors b (ι g) x))) x=colors b (ι g) x := by
    have h : image (colors b (ι g) x) := ⟨g,rfl⟩
    simpa only [rep,dite_eq_left h] using Classical.choose_spec h
  refine ⟨fs.map rep,?_⟩
  intro g
  let r := rep (colors b (ι g) x)
  refine ⟨r,List.mem_map_of_mem (all _),g ⋆ ι r,?_,?_⟩
  · change colors b (g ⋆ ι r) x=x
    rw [colors_mul,show colors b (ι r) x=colors b (ι g) x from repval g,
      ← colors_mul,GroupLaw.mul_inv,colors_one]
  · simp [GroupLaw.assoc]

end MullerSchupp.GroupTree
