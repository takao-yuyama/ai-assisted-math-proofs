import WNGeometryQuasiTree
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The Gromov boundary of a possibly non-proper graph satisfying the
bottleneck inequality is totally separated. We use double-index limits
of the Gromov product and the usual product neighbourhoods at infinity.
No infinite geodesic ray or local finiteness assumption is needed. -/
namespace WellNestedWordProblem.Geometry.SequenceBoundary
open Set WellNestedWordProblem.Geometry.Layers
variable {V : Type} {E : V→V→Prop} {D : Distance V}

/-- The (possibly half-integral) Gromov product is at least n. -/
def Deep (D : Distance V) (o : V) (n : Nat) (x y : V) := 2*n+D.d x y≤D.d o x+D.d o y

def Same (E : V→V→Prop) (D : Distance V) (o : V) (n : Nat) (x y : V) :=
  WalkIn E (fun z => n≤D.d o z) x y

private theorem same_sym (X : Graph E D) {o n x y} (s : Same E D o n x y) : Same E D o n y x := by
  induction s with
  | nil a => exact .nil a
  | snoc p step a ih => exact (.snoc (.nil a) (X.reverse _ _ step) p.last : WalkIn E _ _ _).trans ih

theorem common_exterior (X : Graph E D) (o : V) (n : Nat) {x y : V} (h : Deep D o n x y) :
    Same E D o n x y := by
  obtain ⟨s⟩ := X.segments x y
  have safe {i : Nat} (hi : i≤D.d x y) : n≤D.d o (s.pt i) := by
    have left := s.exactDist 0 i (Nat.zero_le _) hi
    rw [s.start,Nat.sub_zero] at left
    have right := s.exactDist i (D.d x y) hi (Nat.le_refl _)
    rw [s.finish] at right
    have a := D.triangle o (s.pt i) x
    rw [D.symm (s.pt i) x] at a
    have b := D.triangle o (s.pt i) y
    unfold Deep at h
    omega
  have path := piece s 0 (D.d x y) (Nat.zero_le _) (Nat.le_refl _) (fun z => n≤D.d o z) (fun i _ hi => safe hi)
  simpa only [Same,s.start,s.finish] using path

private theorem radial_tail (X : Graph E D) {o x : V} {n} (hx : n≤D.d o x) :
    ∃ u, D.d o u=n ∧ D.d u x=D.d o x-n ∧ Same E D o n u x := by
  obtain ⟨s⟩ := X.segments o x
  have last := s.exactDist n (D.d o x) hx (Nat.le_refl _)
  rw [s.finish] at last
  have path := piece s n (D.d o x) hx (Nat.le_refl _)
    (fun z => n≤D.d o z) (by intro i h hi; rw [along s hi]; exact h)
  exact ⟨s.pt n,along s hx,last,by simpa only [Same,s.finish] using path⟩

theorem product_of_exterior (X : Graph E D) {B : Nat} (blocked : Bottleneck E D B)
    (o : V) (n : Nat) {x y : V} (s : Same E D o (n+2*B+1) x y) : Deep D o n x y := by
  let m := n+2*B+1
  obtain ⟨u,ru,du,ux⟩ := radial_tail X (o:=o) (n:=m) (x:=x) s.first
  obtain ⟨v,rv,dv,vy⟩ := radial_tail X (o:=o) (n:=m) (x:=y) s.last
  have near := shell_bound X blocked o u v m ru rv ((ux.trans s).trans (same_sym X vy))
  have a := D.triangle x u v
  rw [D.symm x u] at a
  have b := D.triangle x v y
  have lo := s.first; have hi := s.last
  change n+2*B+1≤D.d o x at lo
  change n+2*B+1≤D.d o y at hi
  dsimp [m,Deep] at *
  omega

def EventuallyBoth (F : V→V→Prop) (s t : Nat→V) :=
  ∃ k, ∀ i j, k≤i → k≤j → F (s i) (t j)

private theorem strengthen {A B : V→V→Prop} {s t : Nat→V} (imp : ∀ x y, A x y → B x y)
    (h : EventuallyBoth A s t) : EventuallyBoth B s t := by
  obtain ⟨k,b⟩ := h
  exact ⟨k,fun i j hi hj => imp _ _ (b i j hi hj)⟩

private theorem chain {o n} {s t u : Nat→V} (a : EventuallyBoth (Same E D o n) s t)
    (b : EventuallyBoth (Same E D o n) t u) : EventuallyBoth (Same E D o n) s u := by
  obtain ⟨k,bk⟩ := a
  obtain ⟨l,bl⟩ := b
  let q := max k l
  exact ⟨q,fun i j hi hj => (bk i q (Nat.le_trans (Nat.le_max_left ..) hi) (Nat.le_max_left ..)).trans
    (bl q j (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) hj))⟩

private theorem reversed (X : Graph E D) {o n} {s t : Nat→V} (a : EventuallyBoth (Same E D o n) s t) :
    EventuallyBoth (Same E D o n) t s := by
  obtain ⟨k,b⟩ := a
  exact ⟨k,fun i j hi hj => same_sym X (b j i hj hi)⟩

abbrev Sequence (D : Distance V) (o : V) :=
  {s : Nat→V // ∀ n, EventuallyBoth (Deep D o n) s s}

def equivalent (D : Distance V) (o : V) (s t : Sequence D o) :=
  ∀ n, EventuallyBoth (Deep D o n) s.val t.val

private theorem all_same (X : Graph E D) {B : Nat} (blocked : Bottleneck E D B) {o}
    (s t : Sequence D o) : equivalent D o s t ↔ ∀ n, EventuallyBoth (Same E D o n) s.val t.val :=
  ⟨fun eq n => strengthen (fun _ _ => common_exterior X o n) (eq n),
   fun eq n => strengthen (fun _ _ => product_of_exterior X blocked o n) (eq _)⟩

def relation (X : Graph E D) {B : Nat} (blocked : Bottleneck E D B) (o : V) : Setoid (Sequence D o) where
  r := equivalent D o
  iseqv := ⟨fun s => s.property,fun {_ _} eq =>
    (all_same X blocked _ _).mpr (fun n => reversed X ((all_same X blocked _ _).mp eq n)),
    fun {_ _ _} h k => (all_same X blocked _ _).mpr (fun n =>
      chain ((all_same X blocked _ _).mp h n) ((all_same X blocked _ _).mp k n))⟩

def Boundary (X : Graph E D) {B : Nat} (blocked : Bottleneck E D B) (o : V) :=
  Quotient (relation X blocked o)

variable (X : Graph E D) {B : Nat} (blocked : Bottleneck E D B) (o : V)

private noncomputable def repr (z : Boundary X blocked o) : Sequence D o := Quotient.out z

private def Close (x y : Boundary X blocked o) (n : Nat) :=
  EventuallyBoth (Deep D o n) (repr X blocked o x).val (repr X blocked o y).val

private def Level (x y : Boundary X blocked o) (n : Nat) :=
  EventuallyBoth (Same E D o n) (repr X blocked o x).val (repr X blocked o y).val

/-- Gromov-product neighbourhood topology. Replacing representatives
changes thresholds by at most an additive bottleneck constant. -/
instance instTopologicalSpaceBoundary : TopologicalSpace (Boundary X blocked o) where
  IsOpen U := ∀ x∈U, ∃ n, ∀ y, Close X blocked o x y n → y∈U
  isOpen_univ := fun _ _ => ⟨0,fun _ _ => trivial⟩
  isOpen_inter := by
    intro U W u w x hx
    obtain ⟨n,hu⟩ := u x hx.1
    obtain ⟨m,hw⟩ := w x hx.2
    have smaller {i j : Nat} (small : i≤j) {a b : Boundary X blocked o} :
        Close X blocked o a b j → Close X blocked o a b i :=
      strengthen (fun x y (h : Deep D o j x y) => by dsimp [Deep] at *; omega)
    exact ⟨max n m,fun y h => ⟨hu y (smaller (Nat.le_max_left ..) h),
      hw y (smaller (Nat.le_max_right ..) h)⟩⟩
  isOpen_sUnion := by
    intro U opens x hx
    obtain ⟨s,hs,mem⟩ := hx
    obtain ⟨n,inside⟩ := opens s hs x mem
    exact ⟨n,fun y h => ⟨s,hs,inside y h⟩⟩

private theorem level_open (x : Boundary X blocked o) (n : Nat) :
    IsClopen {y | Level X blocked o x y n} := by
  have stronger {a b : Boundary X blocked o} : Close X blocked o a b n → Level X blocked o a b n :=
    strengthen (fun _ _ => common_exterior X o n)
  constructor
  · apply isOpen_compl_iff.mp
    intro t no
    exact ⟨n,fun y close both => no (chain both (reversed X (stronger close)))⟩
  · intro t inc
    exact ⟨n,fun y close => chain inc (stronger close)⟩

/-- Distinct points at infinity are separated by a clopen condition on a
finite exterior component, including in the infinitely valent case. -/
theorem totally_separated : TotallySeparatedSpace (Boundary X blocked o) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y ne
  have notAll : ¬∀ n, Level X blocked o x y n := by
    intro all
    have eq := (all_same X blocked (repr X blocked o x) (repr X blocked o y)).mpr all
    have same := Quotient.sound (s:=relation X blocked o) eq
    exact ne ((Quotient.out_eq x).symm.trans (same.trans (Quotient.out_eq y)))
  obtain ⟨n,bad⟩ := Classical.not_forall.mp notAll
  refine ⟨_,level_open X blocked o x n,?_,bad⟩
  exact (all_same X blocked (repr X blocked o x) _).mp (repr X blocked o x).property n

#print axioms totally_separated
end WellNestedWordProblem.Geometry.SequenceBoundary
