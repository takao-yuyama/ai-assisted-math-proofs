import OptimalCutGeometry

/-! Existence and pairwise nesting of optimum cuts for all pairs of escaping
rays separable at bounded cost. The almost-disjoint corner argument optimizes
first the boundary size and then the finite crossing count. -/
namespace MullerSchupp.OptimalCutSelection
open MullerSchupp.OptimalCutGeometry MullerSchupp.FiniteTightCuts MullerSchupp.OptimalCutScore
variable {X : Type} {adj : X → X → Prop}

private theorem least {P : Nat → Prop} (n : Nat) (hn : P n) : ∃ m,P m ∧ ∀k,P k → m≤k := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃j,j<n ∧ P j
    · obtain ⟨j,lt,h⟩ := earlier; exact ih j lt h
    · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt (fun lt => earlier ⟨j,lt,hj⟩)⟩

def Optimal (k : Nat) (r s : Ray adj) (f : Cut X) := Minimum r s f ∧ weight adj f≤k ∧
  ∀ g, Minimum r s g → score adj k f≤score adj k g

theorem exists_optimal {k : Nat} (r s : Ray adj) {w : Cut X} (finite : MullerSchupp.CutCard.Finite (Boundary adj w))
    (split : Splits r s w) (small : weight adj w≤k) : ∃ f, Optimal k r s f := by
  let cost (v : Nat) := ∃ g, MullerSchupp.CutCard.Finite (Boundary adj g) ∧ Splits r s g ∧ weight adj g=v
  obtain ⟨m,⟨f,ff,fs,fw⟩,min⟩ := least (P := cost) _ ⟨w,finite,split,rfl⟩
  have minF : Minimum r s f := ⟨ff,fs,fun g fg sep => fw ▸ min _ ⟨g,fg,sep,rfl⟩⟩
  let second (v : Nat) := ∃ g, Minimum r s g ∧ score adj k g=v
  obtain ⟨a,⟨g,gm,gs⟩,best⟩ := least (P := second) _ ⟨f,minF,rfl⟩
  exact ⟨g,gm,Nat.le_trans (gm.2.2 _ finite split) small,fun h hm => gs ▸ best _ ⟨h,hm,rfl⟩⟩

theorem bound_of_weight {f : Cut X} {k : Nat} (finite : MullerSchupp.CutCard.Finite (Boundary adj f)) (cap : weight adj f≤k) :
    BoundaryBound adj k f := ⟨MullerSchupp.CutCard.elements (Boundary adj f),cap,fun _ a b => ((MullerSchupp.CutCard.elements_spec finite).2 _).mpr ⟨a,b⟩⟩

theorem score_neg (adj : X → X → Prop) (k : Nat) (f : Cut X) : score adj k (neg f)=score adj k f := by
  have eq : Scored adj k (neg f)=Scored adj k f := by
    funext g; apply propext; simp only [Scored,cross_neg]
  exact congrArg MullerSchupp.CutCard.card eq

theorem optimal_neg {f : Cut X} {k : Nat} {r s : Ray adj} (opt : Optimal k r s f) : Optimal k r s (neg f) :=
  ⟨min_neg opt.1,by simpa only [weight,boundary_neg] using opt.2.1,by simpa only [score_neg] using opt.2.2⟩

noncomputable def color (r : Ray adj) (f : Cut X) : Bool := by classical exact decide (Eventually r f true)

theorem color_spec (r : Ray adj) {f : Cut X} (finite : MullerSchupp.CutCard.Finite (Boundary adj f)) :
    Eventually r f (color r f) := by
  classical
  obtain ⟨b,atEnd⟩ := eventual_cut r finite
  cases b with
  | true => simp [color,atEnd]
  | false =>
    have no : ¬Eventually r f true := fun e => Bool.noConfusion (eventual_unique e atEnd)
    simpa only [color,decide_eq_false no] using atEnd

theorem color_of {r : Ray adj} {f : Cut X} {b : Bool} (yes : Eventually r f b) : color r f=b := by
  classical
  cases b with
  | true => simp [color,yes]
  | false => have no : ¬Eventually r f true := fun e => Bool.noConfusion (eventual_unique e yes); simp [color,no]

theorem split_iff {r s : Ray adj} {f : Cut X} (finite : MullerSchupp.CutCard.Finite (Boundary adj f)) :
    Splits r s f ↔ color r f≠color s f := by
  constructor
  · rintro ⟨b,one,two⟩; rw [color_of one,color_of two]; cases b <;> decide
  · intro diff
    have opposite : color s f= !(color r f) := by cases a : color r f <;> cases b : color s f <;> simp_all
    exact ⟨color r f,color_spec r finite,opposite ▸ color_spec s finite⟩

def oriented (f : Cut X) (a : Bool) := if a then f else neg f

theorem optimal_oriented {r s : Ray adj} {f : Cut X} {k} (opt : Optimal k r s f) (a : Bool) :
    Optimal k r s (oriented f a) := by cases a with | false => exact optimal_neg opt | true => exact opt

theorem orient_cross {f g : Cut X} (cross : Cross f g) (a b : Bool) : Cross (oriented f a) (oriented g b) := by
  cases a <;> cases b
  · exact neg_both_cross cross
  · exact (cross_neg _ _).mpr cross
  · exact cross_symm ((cross_neg _ _).mpr (cross_symm cross))
  · exact cross

theorem color_oriented (r : Ray adj) {f : Cut X} (finite : MullerSchupp.CutCard.Finite (Boundary adj f)) (b : Bool) :
    color r (oriented f b)=decide (color r f=b) := by
  cases b with
  | false =>
    have eq := color_of (eventually_neg (color_spec r finite))
    change color r (neg f)=_; rw [eq]; cases color r f <;> rfl
  | true => change color r f=_; cases color r f <;> rfl

def Hit (r s : Ray adj) (f g : Cut X) (a b : Bool) :=
  (color r f=a ∧ color r g=b) ∨ (color s f=a ∧ color s g=b)

theorem separates_corner {r s : Ray adj} {f g : Cut X} (ff : MullerSchupp.CutCard.Finite (Boundary adj f)) (fg : MullerSchupp.CutCard.Finite (Boundary adj g))
    (different : color r f≠color s f ∨ color r g≠color s g) {a b : Bool} (hit : Hit r s f g a b) :
    Splits r s (both (oriented f a) (oriented g b)) := by
  have ends (u : Ray adj) : Eventually u (both (oriented f a) (oriented g b)) ((decide (color u f=a)) && (decide (color u g=b))) := by
    have of1 : MullerSchupp.CutCard.Finite (Boundary adj (oriented f a)) := by cases a <;> simpa [oriented,boundary_neg] using ff
    have of2 : MullerSchupp.CutCard.Finite (Boundary adj (oriented g b)) := by cases b <;> simpa [oriented,boundary_neg] using fg
    simpa only [color_oriented u ff,color_oriented u fg] using eventually_and (color_spec u of1) (color_spec u of2)
  rcases hit with yes | yes
  · refine ⟨true,by simpa [yes.1,yes.2] using ends r,?_⟩
    have no : ¬(color s f=a ∧ color s g=b) := by grind
    by_cases h : color s f=a
    · have other : color s g≠b := fun eq => no ⟨h,eq⟩; simpa [h,other] using ends s
    · simpa [h] using ends s
  · refine ⟨false,?_,by simpa [yes.1,yes.2] using ends s⟩
    have no : ¬(color r f=a ∧ color r g=b) := by grind
    by_cases h : color r f=a
    · have other : color r g≠b := fun eq => no ⟨h,eq⟩; simpa [h,other] using ends r
    · simpa [h] using ends r

private theorem oriented_opposite (f g : Cut X) (a b : Bool) :
    opposite (oriented f a) (oriented g b)=both (oriented f (!a)) (oriented g (!b)) := by
  funext x; cases a <;> cases b <;> simp [opposite,both,neg,oriented]

theorem corner_contradiction {k : Nat} (sym : Symmetric adj) (conn : Connected adj)
    {r s t u : Ray adj} {f g : Cut X} (one : Optimal k r s f) (two : Optimal k t u g)
    (cross : Cross f g) (a b : Bool) (here : Hit r s f g a b) (there : Hit t u f g (!a) (!b)) : False := by
  let F := oriented f a
  let D := oriented g b
  have oF := optimal_oriented one a
  have oD := optimal_oriented two b
  have ffd := finite_corners oF.1.1 oD.1.1
  have cutFirst := separates_corner one.1.1 two.1.1 (Or.inl ((split_iff one.1.1).mp one.1.2.1)) here
  have cutSecond : Splits t u (opposite F D) := by
    rw [oriented_opposite]
    exact separates_corner one.1.1 two.1.1 (Or.inr ((split_iff two.1.1).mp two.1.2.1)) there
  have low := oF.1.2.2 _ ffd.1 cutFirst
  have high := oD.1.2.2 _ ffd.2 cutSecond
  have sum := weight_submodular oF.1.1 oD.1.1
  change weight adj F≤weight adj (both F D) at low
  change weight adj D≤weight adj (opposite F D) at high
  have e : weight adj (both F D)=weight adj F := by change weight adj (both F D)+weight adj (opposite F D)≤weight adj F+weight adj D at sum; omega
  have e' : weight adj (opposite F D)=weight adj D := by change weight adj (both F D)+weight adj (opposite F D)≤weight adj F+weight adj D at sum; omega
  have m1 : Minimum r s (both F D) := ⟨ffd.1,cutFirst,fun h hf hs => e ▸ oF.1.2.2 h hf hs⟩
  have m2 : Minimum t u (opposite F D) := ⟨ffd.2,cutSecond,fun h hf hs => e' ▸ oD.1.2.2 h hf hs⟩
  have s1 := oF.2.2 _ m1
  have s2 := oD.2.2 _ m2
  change score adj k F≤score adj k (both F D) at s1
  change score adj k D≤score adj k (opposite F D) at s2
  have strict := score_strict (min_tight sym conn oF.1) (bound_of_weight oF.1.1 oF.2.1) (bound_of_weight oD.1.1 oD.2.1) (orient_cross cross a b)
  change score adj k (both F D)+score adj k (opposite F D)<score adj k F+score adj k D at strict
  omega

private theorem color_cases (a b c d e f g h : Bool) (ab : a≠c) (ef : f≠h) :
    (∃ x y : Bool, ((a=x ∧ b=y) ∨ (c=x ∧ d=y)) ∧ ((e= !x ∧ f= !y) ∨ (g= !x ∧ h= !y))) ∨
    (b≠d ∧ e≠g) := by
  by_cases first : (e= !a ∧ f= !b) ∨ (g= !a ∧ h= !b)
  · exact Or.inl ⟨a,b,Or.inl ⟨rfl,rfl⟩,first⟩
  by_cases next : (e= !c ∧ f= !d) ∨ (g= !c ∧ h= !d)
  · exact Or.inl ⟨c,d,Or.inr ⟨rfl,rfl⟩,next⟩
  · apply Or.inr
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> simp_all

theorem optimal_nested {k : Nat} (sym : Symmetric adj) (conn : Connected adj)
    {r s t u : Ray adj} {f g : Cut X} (one : Optimal k r s f) (two : Optimal k t u g) : ¬Cross f g := by
  intro cross
  have rf := (split_iff one.1.1).mp one.1.2.1
  have tg := (split_iff two.1.1).mp two.1.2.1
  rcases color_cases (color r f) (color r g) (color s f) (color s g) (color t f) (color t g) (color u f) (color u g) rf tg with yes | ⟨rg,tf⟩
  · obtain ⟨a,b,here,there⟩ := yes; exact corner_contradiction sym conn one two cross a b here there
  · have splitG := (split_iff two.1.1).mpr rg
    have splitF := (split_iff one.1.1).mpr tf
    have g_le := two.1.2.2 _ one.1.1 splitF
    have f_le := one.1.2.2 _ two.1.1 splitG
    have mg : Minimum r s g := ⟨two.1.1,splitG,fun h fh hs => Nat.le_trans g_le (one.1.2.2 _ fh hs)⟩
    have mf : Minimum t u f := ⟨one.1.1,splitF,fun h fh hs => Nat.le_trans f_le (two.1.2.2 _ fh hs)⟩
    have ga : Optimal k r s g := ⟨mg,two.2.1,fun h mh => Nat.le_trans (two.2.2 _ mf) (one.2.2 h mh)⟩
    have invF : color s f= !(color r f) := by cases a : color s f <;> cases b : color r f <;> simp_all
    have invG : color s g= !(color r g) := by cases a : color s g <;> cases b : color r g <;> simp_all
    exact corner_contradiction sym conn one ga cross (color r f) (color r g) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨invF,invG⟩)

end MullerSchupp.OptimalCutSelection
