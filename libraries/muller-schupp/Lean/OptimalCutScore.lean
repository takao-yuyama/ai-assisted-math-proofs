import FiniteTightCuts
import CutCard

/-! Finite crossing counts and the strict corner inequality for optimal
cuts (Diekert–Weiß Proposition 3.7). -/
namespace MullerSchupp.OptimalCutScore
open MullerSchupp.FiniteTightCuts
variable {X : Type}
abbrev Cut (X : Type) := X → Bool

def Cross (f g : Cut X) := ∀ a b : Bool, ∃ x, f x=a ∧ g x=b

theorem cross_symm {f g : Cut X} (c : Cross f g) : Cross g f := by
  intro a b; obtain ⟨x,u,v⟩ := c b a; exact ⟨x,v,u⟩

def neg (f : Cut X) : Cut X := fun x => !f x
def both (f g : Cut X) : Cut X := fun x => f x && g x
def opposite (f g : Cut X) : Cut X := both (neg f) (neg g)

theorem cross_neg (f g : Cut X) : Cross (neg f) g ↔ Cross f g := by
  constructor <;> intro cross a b <;> obtain ⟨x,h,k⟩ := cross (!a) b
  · exact ⟨x,by cases a <;> cases fx : f x <;> simp_all [neg],k⟩
  · exact ⟨x,by simp [neg,h],k⟩

theorem corner_pos {f g : Cut X} {h : Cut X} (c : Cross (both f g) h) (b : Bool) :
    ∃x, f x=true ∧ g x=true ∧ h x=b := by
  obtain ⟨x,a,hx⟩ := c true b; have bothAt := Bool.and_eq_true_iff.mp a
  exact ⟨x,bothAt.1,bothAt.2,hx⟩

theorem outside_mono {f h : Cut X} (pos : ∀ b : Bool, ∃x, f x=true ∧ h x=b) (noncross : ¬Cross f h) :
    ∃ b : Bool, ∀x, f x=false → h x=b := by
  classical
  by_cases occurs : ∃x, f x=false ∧ h x=false
  · refine ⟨false,?_⟩; intro x off
    cases hx : h x with
    | false => rfl
    | true =>
      apply False.elim; apply noncross; intro a b
      cases a with
      | false => cases b with | false => exact occurs | true => exact ⟨x,off,hx⟩
      | true => exact pos b
  · refine ⟨true,?_⟩; intro x off; cases hx : h x
    · exact False.elim (occurs ⟨x,off,hx⟩)
    · rfl

theorem at_least_one {f g h : Cut X} (cross : Cross f g) (corner : Cross (both f g) h) :
    Cross f h ∨ Cross g h := by
  classical
  by_cases one : Cross f h
  · exact Or.inl one
  · apply Or.inr; apply Classical.byContradiction; intro two
    have fp (b) : ∃ x, f x=true ∧ h x=b := by obtain ⟨x,a,_,c⟩ := corner_pos corner b; exact ⟨x,a,c⟩
    have gp (b) : ∃ x, g x=true ∧ h x=b := by obtain ⟨x,_,a,c⟩ := corner_pos corner b; exact ⟨x,a,c⟩
    obtain ⟨a,fa⟩ := outside_mono fp one
    obtain ⟨b,gb⟩ := outside_mono gp two
    obtain ⟨y,fy,gy⟩ := cross false false
    have same := (fa y fy).symm.trans (gb y gy)
    obtain ⟨x,out,op⟩ := corner false (!a)
    have contra : h x=a := by
      cases fx : f x with
      | false => exact fa x fx
      | true =>
        cases gx : g x with
        | false => exact (gb x gx).trans same.symm
        | true => simp [both,fx,gx] at out
    rw [contra] at op; cases a <;> contradiction

theorem neg_both_cross {f g : Cut X} (cr : Cross f g) : Cross (neg f) (neg g) := by
  intro a b; obtain ⟨x,h,k⟩ := cr (!a) (!b); exact ⟨x,by simp [neg,h],by simp [neg,k]⟩

theorem both_cross {f g h : Cut X} (one : Cross (both f g) h) (two : Cross (opposite f g) h) :
    Cross f h ∧ Cross g h := by
  have yes (b) := corner_pos one b
  have no (b) := corner_pos two b
  constructor
  · intro a b; cases a with
    | true => obtain ⟨x,fx,_,hx⟩ := yes b; exact ⟨x,fx,hx⟩
    | false => obtain ⟨x,fx,_,hx⟩ := no b; exact ⟨x,by simpa [neg] using fx,hx⟩
  · intro a b; cases a with
    | true => obtain ⟨x,_,gx,hx⟩ := yes b; exact ⟨x,gx,hx⟩
    | false => obtain ⟨x,_,gx,hx⟩ := no b; exact ⟨x,by simpa [neg] using gx,hx⟩

theorem trail_color {adj : X → X → Prop} {x y es} (p : Trail adj x es y) (g : Cut X)
    (same : ∀ e ∈ es, g e.1=g e.2) {e} (mem : e ∈ es) : g e.1=g x := by
  induction p with
  | nil => simp at mem
  | @cons x z y es first rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · exact (ih (fun a ha => same a (List.mem_cons_of_mem _ ha)) tail).trans ((same (x,z) (by simp)).symm)

def Boundary (adj : X → X → Prop) (f : Cut X) (e : Arc X) := adj e.1 e.2 ∧ f e.1≠f e.2

theorem finite_boundary {adj : X → X → Prop} {k} {f : Cut X} (bound : BoundaryBound adj k f) :
    MullerSchupp.CutCard.Finite (Boundary adj f) := by
  obtain ⟨bs,_,all⟩ := bound; exact ⟨bs,fun e he => all e he.1 he.2⟩

theorem finite_crossings (adj : X → X → Prop) (k : Nat) {f : Cut X} (finite : MullerSchupp.CutCard.Finite (Boundary adj f)) :
    MullerSchupp.CutCard.Finite (fun g => Tight adj g ∧ BoundaryBound adj k g ∧ Cross f g) := by
  classical
  obtain ⟨bs,all⟩ := finite
  let choices (x y : X) := Classical.choose (list_separators adj x y k)
  refine ⟨bs.flatMap (fun e => bs.flatMap (fun t => choices e.1 t.1)),?_⟩
  rintro g ⟨tight,cap,cross⟩
  have entry (b : Bool) : ∃e ∈ bs, g e.1=b := by
    obtain ⟨x,fx,gx⟩ := cross false b; obtain ⟨y,fy,gy⟩ := cross true b
    obtain ⟨es,path,steady⟩ := tight x y (gx.trans gy.symm)
    obtain ⟨e,he,changes⟩ := path.cross f (by simp [fx,fy])
    exact ⟨e,all _ ⟨path.arc he,changes⟩,(trail_color path g steady he).trans gx⟩
  obtain ⟨a,ha,off⟩ := entry false
  obtain ⟨b,hb,on⟩ := entry true
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,Classical.choose_spec (list_separators adj _ _ k) g tight cap off on⟩⟩

def Scored (adj : X → X → Prop) (k : Nat) (f g : Cut X) := Tight adj g ∧ BoundaryBound adj k g ∧ Cross f g
noncomputable def score (adj : X → X → Prop) (k : Nat) (f : Cut X) := MullerSchupp.CutCard.card (Scored adj k f)
noncomputable def weight (adj : X → X → Prop) (f : Cut X) := MullerSchupp.CutCard.card (Boundary adj f)

theorem finite_corners {adj : X → X → Prop} {f g : Cut X} (ff : MullerSchupp.CutCard.Finite (Boundary adj f))
    (fg : MullerSchupp.CutCard.Finite (Boundary adj g)) :
    MullerSchupp.CutCard.Finite (Boundary adj (both f g)) ∧ MullerSchupp.CutCard.Finite (Boundary adj (opposite f g)) := by
  have comb := MullerSchupp.CutCard.union ff fg
  constructor <;> apply MullerSchupp.CutCard.mono (Q := fun e => Boundary adj f e ∨ Boundary adj g e) _ comb <;>
    intro e he <;> by_cases same : f e.1=f e.2
  all_goals first | exact Or.inl ⟨he.1,same⟩ | apply Or.inr; refine ⟨he.1,fun eq => he.2 ?_⟩; simp [both,opposite,neg,same,eq]

theorem weight_submodular {adj : X → X → Prop} {f g : Cut X} (ff : MullerSchupp.CutCard.Finite (Boundary adj f))
    (fg : MullerSchupp.CutCard.Finite (Boundary adj g)) :
    weight adj (both f g)+weight adj (opposite f g)≤weight adj f+weight adj g := by
  classical
  have corners := finite_corners ff fg
  apply MullerSchupp.CutCard.compare_four _ _ _ _ corners.1 corners.2 ff fg
  intro e; by_cases edge : adj e.1 e.2
  · cases a : f e.1 <;> cases b : f e.2 <;> cases c : g e.1 <;> cases d : g e.2 <;>
      simp [MullerSchupp.CutCard.ind,Boundary,both,opposite,neg,edge,a,b,c,d]
  · simp [MullerSchupp.CutCard.ind,Boundary,edge]

theorem score_strict {adj : X → X → Prop} {k : Nat} {f g : Cut X}
    (tightF : Tight adj f) (boundF : BoundaryBound adj k f) (boundG : BoundaryBound adj k g) (cross : Cross f g) :
    score adj k (both f g)+score adj k (opposite f g)<score adj k f+score adj k g := by
  classical
  have ff := finite_boundary boundF
  have fg := finite_boundary boundG
  have corners := finite_corners ff fg
  apply MullerSchupp.CutCard.compare_strict _ _ _ _ (finite_crossings adj k corners.1) (finite_crossings adj k corners.2)
    (finite_crossings adj k ff) (finite_crossings adj k fg) (u := f)
  · intro h
    by_cases available : Tight adj h ∧ BoundaryBound adj k h
    · have one := @at_least_one X f g h cross
      have two (c : Cross (opposite f g) h) : Cross f h ∨ Cross g h :=
        (at_least_one (neg_both_cross cross) c).imp (cross_neg _ _).mp (cross_neg _ _).mp
      have bothAt := @both_cross X f g h
      unfold MullerSchupp.CutCard.ind
      grind
    · unfold MullerSchupp.CutCard.ind; grind
  · exact Or.inr ⟨tightF,boundF,cross_symm cross⟩
  · have noSelf : ¬Cross f f := fun c => by obtain ⟨x,a,b⟩ := c true false; rw [a] at b; contradiction
    have noOne : ¬Cross (both f g) f := fun c => by obtain ⟨_,a,_,b⟩ := corner_pos c false; rw [a] at b; contradiction
    have noTwo : ¬Cross (opposite f g) f := fun c => by
      obtain ⟨x,a,_,b⟩ := corner_pos c true
      simp [neg,b] at a
    simp [MullerSchupp.CutCard.ind,noSelf,noOne,noTwo,tightF,boundF,cross_symm cross]

end MullerSchupp.OptimalCutScore
