import MullerSchuppTriangulation

/-! Uniform diameter of the distance-n sphere inside each component outside
the open ball of radius n (Diekert–Weiß, Proposition 6.1). -/
namespace MullerSchupp.Layers
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Triangulation
open MullerSchupp.GrammarDifferences (read read_append)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def Edge (ev : T → G) (x y : G) := ∃ a : T, y=x ⋆ ev a

theorem Edge.reverse (m : Marking ev) {x y : G} (e : Edge ev x y) : Edge ev y x := by
  obtain ⟨a,rfl⟩ := e; obtain ⟨b,inv⟩ := m.symmetric a
  exact ⟨b,by simp [inv,GroupLaw.assoc]⟩

inductive Reach (m : Marking ev) (n : Nat) : G → G → Prop where
  | stay (x : G) : n≤m.norm.len x → Reach m n x x
  | step {x y z} : Reach m n x y → Edge ev y z → n≤m.norm.len z → Reach m n x z

theorem Reach.first {m : Marking ev} {n x y} (p : Reach m n x y) : n≤m.norm.len x := by
  induction p with | stay h => exact h | step _ _ _ ih => exact ih

theorem Reach.last {m : Marking ev} {n x y} (p : Reach m n x y) : n≤m.norm.len y := by cases p <;> assumption

theorem Reach.trans {m : Marking ev} {n x y z} (p : Reach m n x y) (q : Reach m n y z) : Reach m n x z := by
  induction q with | stay _ => exact p | step _ a h ih => exact .step ih a h

theorem Reach.reverse {m : Marking ev} {n x y} (p : Reach m n x y) : Reach m n y x := by
  induction p with
  | stay ha => exact .stay _ ha
  | step prev edge top ih => exact (Reach.step (.stay _ top) (edge.reverse m) prev.last).trans ih

theorem Reach.lower {m : Marking ev} {n k x y} (p : Reach m n x y) (small : k≤n) : Reach m k x y := by
  induction p with
  | stay ha => exact .stay _ (Nat.le_trans small ha)
  | step _ edge endAt ih => exact .step ih edge (Nat.le_trans small endAt)

theorem Reach.exists_word {m : Marking ev} {n x y} (p : Reach m n x y) :
    ∃ w : List T, x ⋆ read ev w=y ∧ ∀ i, i≤w.length → n≤m.norm.len (x ⋆ read ev (w.take i)) := by
  induction p with
  | stay ha => exact ⟨[],by simp,by simpa using ha⟩
  | @step y z prev edge top ih =>
    obtain ⟨w,word,safe⟩ := ih; obtain ⟨a,rfl⟩ := edge
    have val : x ⋆ read ev (w++[a])=y ⋆ ev a := by simp only [read_append,MullerSchupp.GrammarDifferences.read,GroupLaw.mul_one,← GroupLaw.assoc,word]
    refine ⟨w++[a],val,?_⟩
    intro i hi; by_cases early : i≤w.length
    · rw [List.take_append_of_le_length early]; exact safe i early
    · have last : i=(w++[a]).length := by simp at hi ⊢; omega
      rw [last,List.take_length,val]; exact top

theorem Reach.fromWord_zero (m : Marking ev) (x : G) (w : List T) : Reach m 0 x (x ⋆ read ev w) := by
  induction w generalizing x with
  | nil => simpa using Reach.stay (m := m) (n := 0) x (Nat.zero_le _)
  | cons a w ih =>
    have base := Reach.step (Reach.stay (m := m) (n := 0) x (Nat.zero_le _)) (show Edge ev x (x ⋆ ev a) from ⟨a,rfl⟩) (Nat.zero_le _)
    simpa [MullerSchupp.GrammarDifferences.read,GroupLaw.assoc] using base.trans (ih (x ⋆ ev a))

theorem Reach.zero (m : Marking ev) (x y : G) : Reach m 0 x y := by
  obtain ⟨w,eq⟩ := m.generates (ι x ⋆ y)
  simpa [eq,MullerSchupp.PathGrowth.inv_left'] using Reach.fromWord_zero m x w

theorem offset_cut (p w s : List T) {i : Nat} (bound : i≤w.length) :
    point ev (p++w++s) (p.length+i)=read ev p ⋆ read ev (w.take i) := by
  simp only [point,List.append_assoc,List.take_add,List.take_append_of_le_length (Nat.le_refl _),List.take_length,
    List.drop_left,List.take_append_of_le_length bound,read_append]

def Triads (m : Marking ev) (K : Nat) :=
  ∀ a b c : List T, read ev (a++b++c)=𝟙 →
  ∃ i j k, i≤a.length ∧ j≤b.length ∧ k≤c.length ∧
    let x := read ev (a.take i)
    let y := read ev a ⋆ read ev (b.take j)
    let z := read ev (a++b) ⋆ read ev (c.take k)
    dist m.norm x y≤K ∧ dist m.norm y z≤K ∧ dist m.norm x z≤K

theorem cfl_triads (m : Marking ev) (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) : ∃ K, Triads m K := by
  obtain ⟨K,tripod⟩ := cfl_tripods m cfl
  refine ⟨K,?_⟩; intro a b c loop
  obtain ⟨i,j,k,ia,aj,jb,bk,kw,one,two,three⟩ := tripod _ loop a.length (a++b).length (by simp) (by simp)
  let v := j-a.length
  let t := k-(a++b).length
  have vb : v≤b.length := by simp only [List.length_append] at jb; dsimp [v]; omega
  have tc : t≤c.length := by simp only [List.length_append] at kw ⊢; dsimp [t]; simp only [List.length_append] at *; omega
  have y : point ev (a++b++c) j=read ev a ⋆ read ev (b.take v) := by
    rw [show j=a.length+v by dsimp [v]; omega]; exact offset_cut a b c vb
  have z : point ev (a++b++c) k=read ev (a++b) ⋆ read ev (c.take t) := by
    rw [show k=(a++b).length+t by dsimp [t]; omega]
    simpa using (offset_cut (ev := ev) (a++b) c [] tc)
  have x : point ev (a++b++c) i=read ev (a.take i) := by simp [point,List.take_append_of_le_length ia]
  rw [x,y] at one
  rw [y,z] at two
  rw [x,z] at three
  exact ⟨i,v,t,ia,vb,tc,one,two,three⟩

/-- Any pair in one connected component outside the open n-ball which is
itself on the n-sphere has distance at most 3K. -/
theorem shell_diameter (m : Marking ev) {K : Nat} (tripods : Triads m K)
    {n : Nat} {g h : G} (hg : m.norm.len g=n) (hh : m.norm.len h=n) (path : Reach m n g h) :
    dist m.norm g h ≤ 3*K := by
  obtain ⟨a,ga,lenA⟩ := m.shortest g
  obtain ⟨c,ch,lenC⟩ := m.shortest (ι h)
  obtain ⟨b,between,safe⟩ := path.exists_word
  have ab : read ev (a++b)=h := by rw [read_append,ga,between]
  have loop : read ev (a++b++c)=𝟙 := by rw [read_append,ab,ch,GroupLaw.mul_inv]
  obtain ⟨i,j,k,ia,jb,kc,xy,yz,xz⟩ := tripods a b c loop
  rw [ga] at xy
  rw [ga,ab] at yz
  rw [ab] at xz
  let x := read ev (a.take i)
  let y := g ⋆ read ev (b.take j)
  let z := h ⋆ read ev (c.take k)
  have lvlY : n≤m.norm.len y := safe j jb
  have lenX : m.norm.len x=i := prefix_minimal m a (ga ▸ lenA) ia
  have lenG : dist m.norm x g=n-i := by
    have b := segment_exact m a (ga ▸ lenA) ia (Nat.le_refl a.length)
    rw [List.take_of_length_le (Nat.le_refl a.length),ga,lenA,hg] at b
    exact b
  have lenH : dist m.norm h z=k := by
    rw [dist_offset]; exact prefix_minimal m c (ch ▸ lenC) kc
  have inverseZ : z ⋆ read ev (c.drop k)=𝟙 := by
    simp only [z,GroupLaw.assoc,← read_append,List.take_append_drop,ch,GroupLaw.mul_inv]
  have tail : m.norm.len z≤n-k := by
    have inv := MullerSchupp.PathGrowth.inv_unique inverseZ
    have small := m.read_le (c.drop k)
    rw [inv,m.norm.inverse,List.length_drop,lenC,m.norm.inverse,hh] at small
    exact small
  have radial (a b : G) : m.norm.len b≤m.norm.len a+dist m.norm a b := by
    simpa [dist,MullerSchupp.PathGrowth.inv_left'] using m.norm.mult a (ι a ⋆ b)
  have towardsX := radial x y
  have towardsZ := radial z y
  have chain1 := triangle m.norm g x h
  have chain2 := triangle m.norm x z h
  change dist m.norm x y≤K at xy
  change dist m.norm y z≤K at yz
  change dist m.norm x z≤K at xz
  rw [dist_symm m.norm z y] at towardsZ
  rw [dist_symm m.norm g x] at chain1
  rw [dist_symm m.norm z h] at chain2
  rw [m.norm.inverse,hh] at lenC
  omega

end MullerSchupp.Layers
