import GrammarDifferences
import CyclicWeightCoordinates
import GridRounding

/-! Distances at the four cuts of a successful head context, and the lift of
a finite unit grid walk along a geodesic in the central quotient. -/
namespace MullerSchupp.CenterGeometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.PathGrowth MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation
open MullerSchupp.CyclicWeightCoordinates (zpow zpow_add zpow_up zpow_down)
variable {G Q N T : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] inv_invol inv_product inv_left inv_left'

def dist (w : WordLength G) (a b : G) := w.len (ι a ⋆ b)

@[simp] theorem dist_refl (w : WordLength G) (a : G) : dist w a a = 0 := by
  simp [dist,w.unit]

theorem dist_symm (w : WordLength G) (a b : G) : dist w a b = dist w b a := by
  simpa [dist] using (w.inverse (ι a ⋆ b)).symm

@[simp] theorem dist_translate (w : WordLength G) (g a b : G) :
    dist w (g ⋆ a) (g ⋆ b) = dist w a b := by simp [dist,GroupLaw.assoc]

@[simp] theorem dist_offset (w : WordLength G) (g a : G) : dist w g (g ⋆ a) = w.len a := by
  simp [dist]

theorem triangle (w : WordLength G) (a b c : G) :
    dist w a c ≤ dist w a b + dist w b c := by
  simpa [dist,GroupLaw.assoc] using w.mult (ι a ⋆ b) (ι b ⋆ c)

def Near (e a b : Nat) : Prop := a ≤ b + e ∧ b ≤ a + e

theorem Near.symm {e a b} (h : Near e a b) : Near e b a := ⟨h.2,h.1⟩

theorem length_perturb (w : WordLength G) {a b a' b' : G} {D : Nat}
    (ha : dist w a a' ≤ D) (hb : dist w b b' ≤ D) :
    Near (2*D) (dist w a b) (dist w a' b') := by
  have h := triangle w a a' b
  have i := triangle w a' b' b
  have j := triangle w a' a b'
  have k := triangle w a b b'
  rw [dist_symm w b' b] at i
  rw [dist_symm w a' a] at j
  constructor <;> omega

structure Opposite (w : WordLength G) (E : Nat) (a b c d : G) : Prop where
  first : Near E (dist w a b) (dist w c d)
  second : Near E (dist w b c) (dist w d a)

theorem rectangle (w : WordLength G) (g s q : G) (comm : s ⋆ q = q ⋆ s) :
    Opposite w 0 g (g ⋆ s) (g ⋆ (s ⋆ q)) (g ⋆ q) := by
  have first : dist w (g ⋆ (s ⋆ q)) (g ⋆ q) = w.len s := by
    rw [dist_translate,comm,dist_symm]; exact dist_offset w q s
  have second : dist w (g ⋆ s) (g ⋆ (s ⋆ q)) = w.len q := by
    rw [dist_translate]; exact dist_offset w s q
  constructor
  · simp [Near,first]
  · simp [Near,second,dist_symm w (g ⋆ q) g]

theorem perturb_rectangle (w : WordLength G) {g s q a b c d : G} {D : Nat}
    (comm : s ⋆ q = q ⋆ s)
    (ha : dist w g a ≤ D) (hb : dist w (g ⋆ s) b ≤ D)
    (hc : dist w (g ⋆ (s ⋆ q)) c ≤ D) (hd : dist w (g ⋆ q) d ≤ D) :
    Opposite w (4*D) a b c d := by
  obtain ⟨⟨ab,cd⟩,⟨bc,da⟩⟩ := rectangle w g s q comm
  obtain ⟨a₁,a₂⟩ := length_perturb w ha hb
  obtain ⟨b₁,b₂⟩ := length_perturb w hc hd
  obtain ⟨c₁,c₂⟩ := length_perturb w hb hc
  obtain ⟨d₁,d₂⟩ := length_perturb w hd ha
  constructor <;> constructor <;> omega

variable {h : HeadRules N T} {start : N}

def labelError (w : WordLength G) (ev : T → G) (base : Bases h start) (A : N) : Nat :=
  max (w.len (U ev base A)) (max (w.len (T₀ ev base A)) (w.len (T₀ ev base A ⋆ V ev base A)))

theorem grammar_opposite_bounds (w : WordLength G) (ev : T → G) (base : Bases h start)
    {A : N} {p t r u v : Word T} (sound : RootSound ev h start)
    (ctx : Context h start A p t r) (tree : Head h A u v) {D : Nat}
    (bound : labelError w ev base A ≤ D) :
    Opposite w (4*D) (read ev p) (read ev (p++u)) (read ev (p++u++t)) (read ev (p++u++t++v)) := by
  let g := read ev p ⋆ U ev base A
  let s := firstDiff ev base A u
  let q := gapDiff ev base A t
  have e₂ : g ⋆ s = read ev (p++u) := by simp [g,s,firstDiff,GroupLaw.assoc]
  have e₃ : (g ⋆ (s ⋆ q)) ⋆ T₀ ev base A = read ev (p++u++t) := by
    simp [g,s,q,firstDiff,gapDiff,GroupLaw.assoc]
  have e₄ : (g ⋆ q) ⋆ (T₀ ev base A ⋆ V ev base A) = read ev (p++u++t++v) := by
    rw [read_append,read_append,read_append]
    simp only [GroupLaw.assoc]
    rw [sandwich ev base sound ctx tree]
    simp [g,q,gapDiff,GroupLaw.assoc]
  apply perturb_rectangle w (g := g) (s := s) (q := q) (D := D)
    (commutes_realized ev base sound ctx tree)
  · rw [dist_symm,dist_offset]; unfold labelError at bound; omega
  · simp only [e₂,dist_refl]; omega
  · rw [← e₃,dist_offset]; unfold labelError at bound; omega
  · rw [← e₄,dist_offset]; unfold labelError at bound; omega

def uniformError (w : WordLength G) (ev : T → G) (base : Bases h start) (vs : List N) :=
  (vs.map (labelError w ev base)).sum

theorem labelError_le (w : WordLength G) (ev : T → G) (base : Bases h start)
    {vs : List N} {A : N} (mem : A ∈ vs) : labelError w ev base A ≤ uniformError w ev base vs := by
  induction vs with
  | nil => simp at mem
  | cons v rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [uniformError]
    · have small := ih tail
      simp only [uniformError,List.map_cons,List.sum_cons] at *
      omega

/-- The pullback word seminorm measures distances in the quotient. -/
structure Hom (G Q : Type) [GroupLaw G] [GroupLaw Q] where
  map : G → Q
  unit : map 𝟙 = 𝟙
  mult : ∀ a b, map (a ⋆ b) = map a ⋆ map b

variable [GroupLaw Q]

theorem Hom.inverse (π : Hom G Q) (a : G) : π.map (ι a) = ι (π.map a) := by
  apply inv_unique
  rw [← π.mult,GroupLaw.mul_inv,π.unit]

def Hom.pull (π : Hom G Q) (w : WordLength Q) : WordLength G where
  len a := w.len (π.map a)
  unit := π.unit ▸ w.unit
  mult a b := by rw [π.mult]; exact w.mult _ _
  inverse a := by rw [π.inverse]; exact w.inverse _

theorem Hom.distance (π : Hom G Q) (w : WordLength Q) (a b : G) :
    dist (π.pull w) a b = dist w (π.map a) (π.map b) := by simp [dist,Hom.pull,π.mult,π.inverse]

theorem Hom.power (π : Hom G Q) (a : G) (n : Nat) :
    π.map (MullerSchupp.ParentCosets.pow a n) = MullerSchupp.ParentCosets.pow (π.map a) n := by
  induction n with
  | zero => exact π.unit
  | succ n ih => simp only [MullerSchupp.ParentCosets.pow,π.mult,ih]

theorem zpow_inv (a : G) (j : Int) : ι (zpow a j) = zpow a (-j) := by
  apply Eq.symm; apply inv_unique
  rw [← zpow_add,show j + -j = 0 by omega]; rfl

theorem zpow_central {z : G} (central : ∀ g, z ⋆ g = g ⋆ z) (j : Int) (a : G) :
    zpow z j ⋆ a = a ⋆ zpow z j := by
  have nat (n : Nat) : MullerSchupp.ParentCosets.pow z n ⋆ a = a ⋆ MullerSchupp.ParentCosets.pow z n := by
    induction n with
    | zero => simp [MullerSchupp.ParentCosets.pow]
    | succ n ih => rw [MullerSchupp.ParentCosets.pow,GroupLaw.assoc,central,← GroupLaw.assoc,ih,GroupLaw.assoc]
  cases j with
  | ofNat n => exact nat n
  | negSucc n =>
    have eq := congrArg (fun x => ι (MullerSchupp.ParentCosets.pow z (n+1)) ⋆ (x ⋆ ι (MullerSchupp.ParentCosets.pow z (n+1)))) (nat (n+1))
    simpa [zpow,MullerSchupp.ParentCosets.pow_inv,GroupLaw.assoc] using eq.symm

theorem Hom.kills_zpow (π : Hom G Q) {z : G} (kills : π.map z = 𝟙) (j : Int) :
    π.map (zpow z j) = 𝟙 := by
  have trivialPow (n : Nat) : MullerSchupp.ParentCosets.pow (𝟙 : Q) n = 𝟙 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [MullerSchupp.ParentCosets.pow,ih]
  cases j with
  | ofNat n => simpa [zpow,π.power,kills] using trivialPow n
  | negSucc n => simp [zpow,MullerSchupp.ParentCosets.pow_inv,π.inverse,π.power,kills,trivialPow,
      show ι (𝟙 : Q) = 𝟙 from (inv_unique (GroupLaw.one_mul (𝟙 : Q))).symm]

abbrev Point := Int × Int

def Adjacent (p q : Point) : Prop :=
  (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1-1 ∧ q.2=p.2) ∨
  (q.1=p.1 ∧ q.2=p.2+1) ∨ (q.1=p.1 ∧ q.2=p.2-1)

def vertex (lift : Int → G) (z : G) (p : Point) := lift p.1 ⋆ zpow z p.2

theorem horizontal_distance (π : Hom G Q) (wQ : WordLength Q) (lift : Int → G) {z : G}
    (kills : π.map z = 𝟙) (p q : Point)
    (geodesic : dist wQ (π.map (lift p.1)) (π.map (lift q.1)) = (q.1-p.1).natAbs) :
    dist (π.pull wQ) (vertex lift z p) (vertex lift z q) = (q.1-p.1).natAbs := by
  simpa [Hom.distance,vertex,π.mult,π.kills_zpow kills] using geodesic

theorem difference (lift : Int → G) {z : G} (central : ∀ g, z ⋆ g = g ⋆ z) (p q : Point) :
    ι (vertex lift z p) ⋆ vertex lift z q =
      (ι (lift p.1) ⋆ lift q.1) ⋆ zpow z (q.2-p.2) := by
  have swap := zpow_central central (-p.2) (ι (lift p.1) ⋆ lift q.1)
  rw [show q.2-p.2 = -p.2+q.2 by omega,zpow_add]
  simp only [vertex,inv_product,zpow_inv,← GroupLaw.assoc]
  simpa only [← GroupLaw.assoc] using congrArg (fun a => a ⋆ zpow z q.2) swap

theorem vertical_distance (w : WordLength G) (lift : Int → G) {z : G}
    (central : ∀ g, z ⋆ g = g ⋆ z) (p q : Point) {width : Nat}
    (short : dist w (lift p.1) (lift q.1) ≤ width) :
    Near width (dist w (vertex lift z p) (vertex lift z q)) (w.len (zpow z (q.2-p.2))) := by
  let a := ι (lift p.1) ⋆ lift q.1
  let b := zpow z (q.2-p.2)
  have hi := w.mult a b
  have lo := w.mult (ι a) (a ⋆ b)
  rw [w.inverse,inv_left] at lo
  change w.len a ≤ width at short
  unfold dist; rw [difference lift central]
  change Near width (w.len (a ⋆ b)) (w.len b)
  constructor <;> omega

/-- A finite segment in the quotient with actual one-letter lifts in the
ambient generating alphabet. The two bounds may be negative. -/
structure Segment (ev : T → G) (lo hi : Int) where
  lift : Int → G
  step : ∀ i, lo ≤ i → i < hi → ∃ a : T, lift (i+1) = lift i ⋆ ev a

theorem adjacent_letter {ev : T → G} {lo hi : Int} (seg : Segment ev lo hi)
    {z : G} (central : ∀ g, z ⋆ g = g ⋆ z) (pos : T) (value : ev pos = z)
    (sym : ∀ a : T, ∃ b : T, ev b = ι (ev a)) (p q : Point)
    (pBound : lo ≤ p.1 ∧ p.1 ≤ hi) (qBound : lo ≤ q.1 ∧ q.1 ≤ hi) (step : Adjacent p q) :
    ∃ a : T, vertex seg.lift z q = vertex seg.lift z p ⋆ ev a := by
  rcases step with ⟨east,level⟩ | ⟨west,level⟩ | ⟨fixed,up⟩ | ⟨fixed,down⟩
  · obtain ⟨a,ha⟩ := seg.step p.1 pBound.1 (by omega)
    refine ⟨a,?_⟩; simp only [vertex,east,level,ha,GroupLaw.assoc]
    rw [zpow_central central]
  · obtain ⟨a,ha⟩ := seg.step q.1 qBound.1 (by omega)
    rw [show q.1+1=p.1 by omega] at ha
    obtain ⟨b,hb⟩ := sym a
    refine ⟨b,?_⟩
    simp only [vertex,level,ha,hb,GroupLaw.assoc]
    rw [zpow_central central]; simp
  · exact ⟨pos,by simp [vertex,fixed,up,zpow_up,value,GroupLaw.assoc]⟩
  · obtain ⟨b,hb⟩ := sym pos
    exact ⟨b,by simp [vertex,fixed,down,zpow_down,hb,value,GroupLaw.assoc]⟩

/-- Every cut of the genuine grammar word reads to the associated vertex
when the group path starts at its original grid vertex. -/
theorem grid_word {ev : T → G} {lo hi : Int} (seg : Segment ev lo hi)
    {z : G} (central : ∀ g, z ⋆ g = g ⋆ z) (pos : T) (value : ev pos = z)
    (sym : ∀ a : T, ∃ b : T, ev b = ι (ev a)) (walk : Nat → Point) (L : Nat)
    (bounds : ∀ k, k ≤ L → lo ≤ (walk k).1 ∧ (walk k).1 ≤ hi)
    (steps : ∀ k, k < L → Adjacent (walk k) (walk (k+1))) (closed : walk L = walk 0) :
    ∃ w : Word T, w.length = L ∧ read ev w = 𝟙 ∧
      ∀ k, k ≤ L → vertex seg.lift z (walk 0) ⋆ read ev (w.take k) = vertex seg.lift z (walk k) := by
  classical
  have edge (k : Nat) (hk : k < L) := adjacent_letter seg central pos value sym
    (walk k) (walk (k+1)) (bounds k (by omega)) (bounds _ (by omega)) (steps k hk)
  let letter (k : Nat) : T := if hk : k < L then Classical.choose (edge k hk) else pos
  let word (k : Nat) := (List.range k).map letter
  have all (k : Nat) (hk : k ≤ L) : vertex seg.lift z (walk 0) ⋆ read ev (word k) = vertex seg.lift z (walk k) := by
    induction k with
    | zero => simp [word]
    | succ k ih =>
      have sk : k < L := by omega
      have e : vertex seg.lift z (walk (k+1)) = vertex seg.lift z (walk k) ⋆ ev (letter k) := by
        simpa [letter,sk] using Classical.choose_spec (edge k sk)
      have prev := ih (by omega)
      change vertex seg.lift z (walk 0) ⋆ read ev ((List.range (k+1)).map letter) = _
      rw [List.range_succ,List.map_append,read_append,← GroupLaw.assoc,prev]
      simpa [MullerSchupp.GrammarDifferences.read] using e.symm
  refine ⟨word L, by simp [word], ?_,?_⟩
  · have e := congrArg (fun a => ι (vertex seg.lift z (walk 0)) ⋆ a) (all L (by omega))
    simpa [closed] using e
  · intro k hk
    have take : (word L).take k = word k := by
      simp [word,← List.map_take,List.take_range,Nat.min_eq_left hk]
    rw [take]; exact all k hk

theorem Near.trans {e f a b c : Nat} (h : Near e a b) (k : Near f b c) : Near (e+f) a c :=
  ⟨by have := h.1; have := k.1; omega, by have := h.2; have := k.2; omega⟩

theorem Near.scale (d : Nat) {e a b : Nat} (h : Near e a b) : Near (d*e) (d*a) (d*b) := by
  have h₁ := Nat.mul_le_mul_left d h.1
  have h₂ := Nat.mul_le_mul_left d h.2
  simp only [Nat.mul_add] at *
  exact ⟨h₁,h₂⟩

theorem length_close {i j : Int} {e : Nat} (h : Near e i.natAbs j.natAbs) :
    MullerSchupp.GridRounding.LengthsClose (e : Int) i j := by
  obtain ⟨a,b⟩ := h
  unfold MullerSchupp.GridRounding.LengthsClose MullerSchupp.GridRounding.Within
  omega

theorem unscale_lengths {i j : Int} {P Y e : Nat}
    (h : Near e (P*i.natAbs) (P*j.natAbs)) (small : e < P*Y) :
    MullerSchupp.GridRounding.LengthsClose ((Y : Int)-1) i j := by
  have strict {a b : Nat} (ab : P*a ≤ P*b+e) : a < b+Y := by
    apply Classical.byContradiction
    intro falseLt
    have long : b+Y ≤ a := by omega
    have bound := Nat.mul_le_mul_left P long
    rw [Nat.mul_add] at bound
    omega
  have a := strict h.1
  have b := strict h.2
  unfold MullerSchupp.GridRounding.LengthsClose MullerSchupp.GridRounding.Within
  omega

theorem Opposite.translate (w : WordLength G) {E : Nat} {a b c d : G}
    (o : Opposite w E a b c d) (g : G) : Opposite w E (g ⋆ a) (g ⋆ b) (g ⋆ c) (g ⋆ d) := by
  exact ⟨by simpa using o.first,by simpa using o.second⟩

/-- The numerator and denominator describe a rational slope. The integer
error per unit is measured after multiplication by the denominator. -/
def SlopeAt (w : WordLength G) (z : G) (P D B : Nat) :=
  ∀ j : Int, Near (B+j.natAbs) (D*w.len (zpow z j)) (P*j.natAbs)

structure SideCoordinates (eX eY : Int) (p q r s : Point) : Prop where
  horizontal₁ : MullerSchupp.GridRounding.LengthsClose eX (q.1-p.1) (s.1-r.1)
  horizontal₂ : MullerSchupp.GridRounding.LengthsClose eX (r.1-q.1) (p.1-s.1)
  vertical₁ : MullerSchupp.GridRounding.LengthsClose eY (q.2-p.2) (s.2-r.2)
  vertical₂ : MullerSchupp.GridRounding.LengthsClose eY (r.2-q.2) (p.2-s.2)

/-- Four points from an actual grammar context may use the same rectangle
estimate twice, once in the group and once in the quotient seminorm. -/
theorem grid_sides (π : Hom G Q) (w : WordLength G) (wQ : WordLength Q) (lift : Int → G)
    {z : G} (central : ∀ g, z ⋆ g = g ⋆ z) (kills : π.map z = 𝟙)
    (p q r s : Point) {E Xwidth Yheight Y P D B : Nat} (slope : SlopeAt w z P D B)
    (size : D*E + 2*(D*Xwidth+B+Yheight) < P*Y)
    (geodesic : ∀ a ∈ [p,q,r,s], ∀ b ∈ [p,q,r,s],
      dist wQ (π.map (lift a.1)) (π.map (lift b.1)) = (b.1-a.1).natAbs)
    (width : ∀ a ∈ [p,q,r,s], ∀ b ∈ [p,q,r,s], dist w (lift a.1) (lift b.1) ≤ Xwidth)
    (height : ∀ a ∈ [p,q,r,s], ∀ b ∈ [p,q,r,s], (b.2-a.2).natAbs ≤ Yheight)
    (ambient : Opposite w E (vertex lift z p) (vertex lift z q) (vertex lift z r) (vertex lift z s))
    (quotient : Opposite (π.pull wQ) E (vertex lift z p) (vertex lift z q) (vertex lift z r) (vertex lift z s)) :
    SideCoordinates (E : Int) ((Y : Int)-1) p q r s := by
  have hor (a) (ha : a ∈ [p,q,r,s]) (b) (hb : b ∈ [p,q,r,s]) :=
    horizontal_distance π wQ lift kills a b (geodesic a ha b hb)
  have ver (a) (ha : a ∈ [p,q,r,s]) (b) (hb : b ∈ [p,q,r,s]) :
      Near (D*Xwidth+B+Yheight) (D*dist w (vertex lift z a) (vertex lift z b)) (P*(b.2-a.2).natAbs) := by
    have near := ((vertical_distance w lift central a b (width a ha b hb)).scale D).trans (slope (b.2-a.2))
    have bounded := height a ha b hb
    obtain ⟨left,right⟩ := near
    constructor <;> omega
  have side (a) (ha : a ∈ [p,q,r,s]) (b) (hb : b ∈ [p,q,r,s])
      (c) (hc : c ∈ [p,q,r,s]) (d) (hd : d ∈ [p,q,r,s])
      (ab : Near E (dist w (vertex lift z a) (vertex lift z b)) (dist w (vertex lift z c) (vertex lift z d))) :
      MullerSchupp.GridRounding.LengthsClose ((Y : Int)-1) (b.2-a.2) (d.2-c.2) := by
    have approx := ((ver a ha b hb).symm.trans (ab.scale D)).trans (ver c hc d hd)
    exact unscale_lengths approx (by omega)
  have hp : p ∈ [p,q,r,s] := by simp
  have hq : q ∈ [p,q,r,s] := by simp
  have hr : r ∈ [p,q,r,s] := by simp
  have hs : s ∈ [p,q,r,s] := by simp
  refine ⟨length_close ?_,length_close ?_,side p hp q hq r hr s hs ambient.first,
    side q hq r hr s hs p hp ambient.second⟩
  · simpa only [hor p hp q hq,hor r hr s hs] using quotient.first
  · simpa only [hor q hq r hr,hor s hs p hp] using quotient.second

end MullerSchupp.CenterGeometry
