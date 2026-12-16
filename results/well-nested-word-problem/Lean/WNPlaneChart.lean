import WNPlaneTransversal
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.Pigeonhole

/-! A full-dimensional family in a single linear piece is obtained by
applying the multidimensional van der Waerden theorem to the origin and
the coordinate vectors. The offsets stay in a genuine period monoid. -/
namespace WNPlane.Transversal
open scoped BigOperators Pointwise
variable {r : ℕ} {Y : Type}

def axis (i : Fin r) : Vec r := fun j => if i=j then 1 else 0

structure Chart (rep : Vec r→Vec r) where
  origin : Vec r × Vec r
  periods : AddSubmonoid (Vec r × Vec r)
  correct : ∀z∈periods, rep (origin.1+z.1)=origin.2+z.2
  level : ℕ
  positive : 0<level
  baseStep : periods
  step : Fin r→periods
  coordinates : ∀i j, (step i).val.1 j=baseStep.val.1 j+level*axis i j

theorem exists_chart (rep : Vec r→Vec r) (h : IsSemilinearSet {p : Vec r × Vec r | rep p.1=p.2}) :
    Nonempty (Chart rep) := by
  classical
  obtain ⟨parts,lin,eq⟩ := isSemilinearSet_iff.mp h
  have chooseColor (x : Vec r) : ∃ c : parts, (x,rep x)∈c.val := by
    have hx : (x,rep x)∈{p : Vec r × Vec r | rep p.1=p.2} := rfl
    rw [eq] at hx
    obtain ⟨c,hc,mem⟩ := hx
    exact ⟨⟨c,hc⟩,mem⟩
  let color (x : Vec r) := (chooseColor x).choose
  let s := insert (0 : Vec r) (Finset.univ.image axis)
  obtain ⟨H,pos,u,c,mono⟩ := Combinatorics.exists_mono_homothetic_copy s color
  obtain ⟨o,P,_,chart⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp (lin c.val c.property)
  have at_ (x : Vec r) (hx : x∈s) : ∃z∈P, o+z=(H • x+u,rep (H • x+u)) := by
    have mem := (chooseColor (H • x+u)).choose_spec
    change _∈(color (H • x+u)).val at mem
    rw [mono x hx,chart] at mem
    exact mem
  obtain ⟨z₀,h₀,e₀⟩ := at_ 0 (by simp [s])
  have all (i : Fin r) := at_ (axis i) (by simp [s])
  choose z hz ez using all
  refine ⟨⟨o,P,?_,H,pos,⟨z₀,h₀⟩,fun i => ⟨z i,hz i⟩,?_⟩⟩
  · intro t ht
    have inc : o+t∈c.val := by rw [chart]; exact ⟨t,ht,rfl⟩
    exact (show o+t∈{p : Vec r × Vec r | rep p.1=p.2} by rw [eq]; exact Set.mem_sUnion_of_mem inc c.property)
  · intro i j
    have h₀ := congrArg (fun v : Vec r×Vec r => v.1 j) e₀
    have hi := congrArg (fun v : Vec r×Vec r => v.1 j) (ez i)
    simp only [Prod.fst_add,Pi.add_apply,nsmul_zero,Pi.zero_apply,zero_add,Pi.smul_apply,smul_eq_mul] at h₀ hi
    change (z i).1 j=z₀.1 j+H*axis i j
    omega

def gridStep {rep : Vec r→Vec r} (c : Chart rep) (n : ℕ) (x : Fin r→Fin (n+1)) : c.periods :=
  ∑ i, ((x i).val • c.step i + (n-(x i).val) • c.baseStep)

theorem grid_input {rep : Vec r→Vec r} (c : Chart rep) (n : ℕ) (x : Fin r→Fin (n+1)) (j : Fin r) :
    (gridStep c n x).val.1 j=r*n*c.baseStep.val.1 j+c.level*(x j).val := by
  classical
  let coord : c.periods →+ ℕ := (atCoord j).comp ((AddMonoidHom.fst _ _).comp c.periods.subtype)
  change coord (∑ i, ((x i).val • c.step i+(n-(x i).val) • c.baseStep))=_
  rw [map_sum]
  have term (i : Fin r) : coord ((x i).val • c.step i + (n-(x i).val) • c.baseStep)=
      n*c.baseStep.val.1 j+(if i=j then c.level*(x j).val else 0) := by
    simp only [map_add,map_nsmul,smul_eq_mul]
    change _*(c.step i).val.1 j+_*c.baseStep.val.1 j=_
    rw [c.coordinates]
    have small := Nat.sub_add_cancel (show (x i).val≤n by omega)
    have leq := congrArg (·*c.baseStep.val.1 j) small
    simp only [Nat.add_mul] at leq
    by_cases e : i=j
    · subst i; simp [axis,Nat.mul_add,Nat.mul_comm (x j).val c.level]; omega
    · simp [axis,e]; omega
  simp only [term,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Nat.mul_assoc]

noncomputable def box (r B : ℕ) : Finset (Vec r) :=
  Finset.univ.image (fun x : Fin r→Fin (B+1) => fun i => (x i).val)

theorem mem_box (B : ℕ) (x : Vec r) : x∈box r B ↔ ∀i, x i≤B := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    intro i; exact Nat.le_of_lt_succ (v i).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i => ⟨x i,Nat.lt_succ_of_le (h i)⟩,Finset.mem_univ _,rfl⟩

noncomputable def imageBox (F : Vec r→Y) (B : ℕ) : Finset Y := by
  classical
  exact (box r B).image F

def PolynomialImage (F : Vec r→Y) (d : ℕ) := ∃C, ∀B, (imageBox F B).card ≤ C*(B+1)^d

private theorem outgrow (C K d r : ℕ) (dr : d<r) :
    ∃n : ℕ,C*(K*(n+1)+1)^d < (n+1)^r := by
  let n := C*(K+1)^d
  refine ⟨n,?_⟩
  have le : K*(n+1)+1≤(K+1)*(n+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
  calc C*(K*(n+1)+1)^d ≤ C*((K+1)*(n+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
       _ = n*(n+1)^d := by rw [Nat.mul_pow,←Nat.mul_assoc]
       _ < (n+1)^(d+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (by omega))
       _ ≤ (n+1)^r := Nat.pow_le_pow_right (by omega) dr

theorem chart_collision (F : Vec r→Y) (hF : IsSemilinearSet {p : Vec r × Vec r | F p.1=F p.2})
    {d : ℕ} (growth : PolynomialImage F d) (dr : d<r) :
    ∃ (c : Chart (representative F)) (n : ℕ) (u v : Fin r→Fin (n+1)), u≠v ∧
      (gridStep c n u).val.2=(gridStep c n v).val.2 := by
  classical
  obtain ⟨c⟩ := exists_chart _ (graph_semilinear F hF)
  obtain ⟨C,g⟩ := growth
  let K := Finset.univ.sup c.origin.1 + r*Finset.univ.sup c.baseStep.val.1 + c.level
  obtain ⟨n,large⟩ := outgrow C K d r dr
  let x (u : Fin r→Fin (n+1)) : Vec r := c.origin.1+(gridStep c n u).val.1
  have bd (u) : x u∈box r (K*(n+1)) := by
    apply (mem_box _ _).mpr
    intro j
    change c.origin.1 j+(gridStep c n u).val.1 j≤_
    rw [grid_input]
    have e₁ := Finset.le_sup (f:=c.origin.1) (Finset.mem_univ j)
    have e₂ := Finset.le_sup (f:=c.baseStep.val.1) (Finset.mem_univ j)
    have le := Nat.mul_le_mul_left (r*n) e₂
    have le' := Nat.mul_le_mul_left c.level (Nat.le_of_lt_succ (u j).isLt)
    dsimp [K]; nlinarith only [e₁,le,le',Nat.zero_le n,Nat.zero_le (Finset.univ.sup c.origin.1*n)]
  let paint (u : Fin r→Fin (n+1)) : ↥(imageBox F (K*(n+1))) :=
    ⟨F (x u),Finset.mem_image.mpr ⟨_,bd _,rfl⟩⟩
  have card : Fintype.card ↥(imageBox F (K*(n+1))) < Fintype.card (Fin r→Fin (n+1)) := by
    simpa using (lt_of_le_of_lt (g _) large)
  obtain ⟨u,v,ne,col⟩ := Fintype.exists_ne_map_eq_of_card_lt paint card
  have eq := (representative_eq F (x u) (x v)).mpr (congrArg Subtype.val col)
  rw [show x u=c.origin.1+(gridStep c n u).val.1 from rfl,
    show x v=c.origin.1+(gridStep c n v).val.1 from rfl,
    c.correct _ (gridStep c n u).property,c.correct _ (gridStep c n v).property] at eq
  exact ⟨c,n,u,v,ne,add_left_cancel eq⟩

#print axioms chart_collision
end WNPlane.Transversal
