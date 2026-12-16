import WNQuotientManyRegions

/-! One width scale suffices for all finite grids. Region mass is at
least the threshold, and at most half the marks of a single row. -/
namespace WellNestedWordProblem.Quotient.GridScale
open WellNestedMCFG WellNestedWordProblem.Quotient.ManyRegions WellNestedWordProblem.Quotient.RegionPartition WellNestedWordProblem.Quotient.RegionTree
  WellNestedWordProblem.Quotient.RegionInterfaces
variable {N T : Type} {G : Grammar T N}

def scale (B a : Nat) := 4*(B+a+1)
def threshold (p B a : Nat) := p/(scale B a)+1
def upper (p B a : Nat) := B*(threshold p B a-1)+a

theorem bounds (p B a b s : Nat) (hb : 0<b) (inside : 2*(scale B a*b)*(2*b*(s+1))<p) :
    0<threshold p B a ∧ threshold p B a≤p ∧ p≤scale B a*threshold p B a ∧
    2*upper p B a≤p ∧ upper p B a<p := by
  have Lpos : 0<scale B a := by unfold scale; omega
  have big : scale B a≤p := by
    have h := Nat.le_mul_of_pos_right (scale B a) hb
    have h' := Nat.le_mul_of_pos_right (scale B a*b) (show 0<2*b*(s+1) by positivity)
    nlinarith [inside,h,h']
  have ppos : 0<p := Lpos.trans_le big
  have quot := Nat.div_mul_le_self p (scale B a)
  have under := Nat.lt_mul_div_succ p Lpos
  have next : p≤scale B a*threshold p B a := under.le
  have part : 4*B≤scale B a := by unfold scale; omega
  have cap := (Nat.mul_le_mul_right (p/(scale B a)) part).trans (by simpa [Nat.mul_comm] using quot)
  have ap : 4*a≤p := (show 4*a≤scale B a by unfold scale; omega).trans big
  have lim : 2*upper p B a≤p := by
    simp only [upper,threshold,Nat.add_sub_cancel]; nlinarith [cap,ap]
  have double : 2≤scale B a := by unfold scale; omega
  have small := (Nat.mul_le_mul_left (p/(scale B a)) double).trans quot
  exact ⟨Nat.zero_lt_succ _,by unfold threshold; omega,next,lim,by omega⟩

theorem balanced (p B a b s m : Nat) (hb:0<b) (inside:2*(scale B a*b)*(2*b*(s+1))<p)
    (many:threshold p B a≤(2*b)*m) (few:m≤upper p B a) :
    p≤2*(scale B a*b)*m ∧ 2*m≤p := by
  obtain ⟨_,_,cover,cap,_⟩ := bounds p B a b s hb inside
  exact ⟨cover.trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (scale B a) many),
    (Nat.mul_le_mul_left 2 few).trans cap⟩

theorem density {f : T→Nat} {n p M U : Nat} {c : Cut G}
    (state:State f M U c) (full:MCFG.value f (output c.top).flatten=p*n)
    (npos:0<n) (mpos:0<M) (fits:M≤p) : n≤3*U*(good (forest c.children)).length := by
  obtain ⟨good_,left⟩ := supply state
  rw [full] at left
  have init : (M-1)+n≤p*n := by
    have slack : p-1≤(p-1)*n := Nat.le_mul_of_pos_right _ npos
    have prod : p*n=(p-1)*n+n := by rw [←Nat.succ_mul]; congr 1; omega
    omega
  have rows : n≤U*(forest c.children).length := by omega
  have bound : (forest c.children).length≤3*(good (forest c.children)).length := by omega
  exact rows.trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left U bound)

#print axioms bounds
#print axioms balanced
#print axioms density
end WellNestedWordProblem.Quotient.GridScale
