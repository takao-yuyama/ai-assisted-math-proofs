import SurfaceMCFGTwoSheets

/-! An explicit index-two surface embedding, together with its word encoding. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cayley
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Hom)
open MullerSchupp.PathGrowth
open MullerSchupp.GrammarDifferences (read)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] inv_product inv_invol inv_left inv_left'

def axisOf (a : Bool) (i : Fin n) : Axis n := if a then .inl i else .inr i
def genAt (a : Bool) (i : Fin n) := standard (axisOf a i)

def block (zero : B) (f h : Fin k→B) (i : Fin (2*k+1)) : B :=
  if e : i.val=0 then zero else if l : i.val≤k then f ⟨i.val-1,by omega⟩ else h ⟨i.val-k-1,by omega⟩

@[simp] theorem block_zero (z : B) (f h : Fin k→B) : block z f h 0=z := by simp [block]
@[simp] theorem block_0 (z : B) (f h : Fin k→B) (j : Fin k) : block z f h (sheet0 j)=f j := by
  simp [block,sheet0,show j.val+1≤k by omega]
@[simp] theorem block_1 (z : B) (f h : Fin k→B) (j : Fin k) : block z f h (sheet1 j)=h j := by
  simp [block,sheet1,show ¬k+j.val+1≤k by omega]
  congr 1; apply Fin.ext; simp; omega

theorem block_cases {P : Fin (2*k+1)→Prop} (z : P 0) (a : ∀i,P (sheet0 i)) (b : ∀i,P (sheet1 i)) (i) : P i := by
  by_cases nil : i.val=0
  · have eq : i=0 := Fin.ext nil
    exact eq ▸ z
  by_cases left : i.val≤k
  · let j : Fin k := ⟨i.val-1,by omega⟩
    have eq : sheet0 j=i := Fin.ext (by dsimp [j,sheet0]; omega)
    exact eq ▸ a j
  · let j : Fin k := ⟨i.val-k-1,by omega⟩
    have eq : sheet1 j=i := Fin.ext (by dsimp [j,sheet1]; omega)
    exact eq ▸ b j

def tailValue [GroupLaw G] (gen : Axis n→G) (idx : Fin k→Fin n) :=
  prodG ((List.finRange k).map (fun i => comm (gen (.inl (idx i))) (gen (.inr (idx i)))))

theorem low_rel [GroupLaw G] (gen : Axis (k+1)→G) :
    read (signedGen gen) (relator (k+1))=comm (gen (.inl 0)) (gen (.inr 0)) ⋆ tailValue gen old := by
  rw [read_rel,handles_low]; simp [grpBlocks,tailValue,prodG,List.map_map,Function.comp_def]

theorem high_rel [GroupLaw G] (gen : Axis (2*k+1)→G) :
    read (signedGen gen) (relator (2*k+1))=comm (gen (.inl 0)) (gen (.inr 0)) ⋆
      (tailValue gen sheet0 ⋆ tailValue gen sheet1) := by
  rw [read_rel,handles_high]; simp [grpBlocks,tailValue,prodG,List.map_map,Function.comp_def,prodG_append]

def aWord (k : Nat) : Word (k+1) := [.a 0 true]
def cWord (a : Bool) (i : Fin k) : Word (k+1) := [generator (axisOf a (old i)) true]
def encoding (k : Nat) (a : Bool) : Fin (2*k+1)→Word (k+1) :=
  block (if a then aWord k++aWord k else [.b 0 true]) (cWord a)
    (fun i => aWord k++cWord a i++back (aWord k))
def code {k : Nat} : Axis (2*k+1)→Word (k+1)
  | .inl i => encoding k true i
  | .inr i => encoding k false i

def embedded {k : Nat} (i : Axis (2*k+1)) := vertex (code i)

private theorem headA (k : Nat) : vertex (aWord k)=genAt true (0:Fin (k+1)) := rfl
private theorem oldC (s : Bool) (i : Fin k) : vertex (cWord s i)=genAt s (old i) := rfl

theorem encoded_relation (k : Nat) : read (signedGen (@embedded k)) (relator (2*k+1))=𝟙 := by
  let a := genAt true (0:Fin (k+1))
  let b := genAt false (0:Fin (k+1))
  let c := tailValue (@standard (k+1)) old
  have l : comm a b ⋆ c=𝟙 := (low_rel (@standard (k+1))).symm.trans ((word_read _).symm.trans (relator_one _))
  have cEq := inv_unique l
  have t0 : tailValue (@embedded k) sheet0=c := by simp [tailValue,c,embedded,code,encoding,oldC,genAt,axisOf]
  have t1 : tailValue (@embedded k) sheet1=conj a c := by
    unfold tailValue
    simp only [embedded,code,encoding,block_1,vertex_append,vertex_back,headA,oldC]
    change prodG ((List.finRange k).map (fun i => comm (conj a _) (conj a _)))=_
    calc _=prodG (((List.finRange k).map (fun i => comm (standard (.inl (old i))) (standard (.inr (old i))))).map (conj a)) := by
          simp [List.map_map,Function.comp_def,comm,conj,GroupLaw.assoc,a,genAt,axisOf]
         _=_ := prodG_conj .. 
  rw [high_rel,t0,t1]
  change comm (vertex (encoding k true 0)) (vertex (encoding k false 0)) ⋆ (c ⋆ conj a c)=𝟙
  simp only [encoding,block_zero,ite_true,Bool.false_eq_true,ite_false,vertex_append,headA]
  change comm (a ⋆ a) b ⋆ (c ⋆ conj a c)=𝟙
  rw [cEq]
  simp [comm,conj,GroupLaw.assoc]

def coverHom (k : Nat) : Hom (Vertex (2*k+1)) (Vertex (k+1)) := presentedHom embedded (encoded_relation k)

def firstTail (k : Nat) := tailValue (@standard (2*k+1)) sheet0
def sheetGen (k : Nat) (q : Bool) (i : Fin (k+1)) : Sheets (Vertex (2*k+1)) :=
  Fin.cases (if q then exchange 𝟙 (genAt true 0) else fixed (genAt false 0) (ι(firstTail k) ⋆ genAt false 0))
    (fun j => fixed (genAt q (sheet0 j)) (genAt q (sheet1 j))) i

def schreierGen (k : Nat) : Axis (k+1)→Sheets (Vertex (2*k+1))
  | .inl i => sheetGen k true i
  | .inr i => sheetGen k false i

theorem schreier_relation (k : Nat) : read (signedGen (schreierGen k)) (relator (k+1))=𝟙 := by
  let a := genAt true (0:Fin (2*k+1))
  let b := genAt false (0:Fin (2*k+1))
  let c := firstTail k
  let d := tailValue (@standard (2*k+1)) sheet1
  have upper : comm a b ⋆ (c ⋆ d)=𝟙 := (high_rel (@standard (2*k+1))).symm.trans ((word_read _).symm.trans (relator_one _))
  have tails : tailValue (schreierGen k) old=fixed c d := by
    unfold tailValue
    change prodG ((List.finRange k).map (fun i => comm (fixed _ _) (fixed _ _ : Sheets (Vertex (2*k+1)))))=_
    simp only [fixed_comm]
    exact prodG_fixed .. 
  rw [low_rel,tails]
  change comm (exchange 𝟙 a) (fixed b (ι c ⋆ b)) ⋆ fixed c d=𝟙
  rw [first_comm,fixed_mul,GroupLaw.inv_mul,GroupLaw.assoc,upper,fixed_unit]

def schreier (k : Nat) : Hom (Vertex (k+1)) (Sheets (Vertex (2*k+1))) := presentedHom _ (schreier_relation k)

def Lifted (k : Nat) (x : Vertex (2*k+1)) : Prop :=
  ∃y,(schreier k).map ((coverHom k).map x)=fixed x y

private theorem schreier_at (k : Nat) (q : Bool) (i : Fin (k+1)) :
    (schreier k).map (genAt q i)=sheetGen k q i := by
  cases q <;> exact presented_on_standard .. 

private theorem lifted_basis (k : Nat) (q : Bool) (i : Fin (2*k+1)) : Lifted k (genAt q i) := by
  have map0 (j : Fin (2*k+1)) : (coverHom k).map (genAt q j)=vertex (encoding k q j) := by
    cases q <;> exact presented_on_standard ..
  apply block_cases (P := fun j => Lifted k (genAt q j)) ?_ ?_ ?_ i
  · unfold Lifted; rw [map0,encoding,block_zero]
    cases q with
    | false =>
      change ∃y,(schreier k).map (genAt false 0)=fixed _ y
      rw [schreier_at]; exact ⟨_,rfl⟩
    | true =>
      change ∃y,(schreier k).map (vertex (aWord k++aWord k))=fixed _ y
      rw [vertex_append,headA,(schreier k).mult,schreier_at]
      exact ⟨genAt true (0:Fin (2*k+1)),by change exchange 𝟙 _ ⋆ exchange 𝟙 _=_; simp⟩
  · intro j
    unfold Lifted; rw [map0,encoding,block_0,oldC,schreier_at]
    exact ⟨_,rfl⟩
  · intro j
    unfold Lifted; rw [map0,encoding,block_1,vertex_append,vertex_append,vertex_back,headA,oldC,
      (schreier k).mult,(schreier k).mult,(schreier k).inverse,schreier_at,schreier_at]
    change ∃y,exchange 𝟙 _ ⋆ fixed _ _ ⋆ ι(exchange 𝟙 _) = fixed _ y
    refine ⟨genAt true (0:Fin (2*k+1)) ⋆ genAt q (sheet0 j) ⋆ ι(genAt true (0:Fin (2*k+1))),?_⟩
    have one : ι(𝟙 : Vertex (2*k+1))=𝟙 := (inv_unique (by simp)).symm
    simp [one]

private theorem lifted_mul {x y : Vertex (2*k+1)} (a : Lifted k x) (b : Lifted k y) : Lifted k (x ⋆ y) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,l⟩ := b
  exact ⟨s ⋆ t,by rw [(coverHom k).mult,(schreier k).mult,h,l,fixed_mul]⟩

private theorem lifted_inv {x : Vertex (2*k+1)} (a : Lifted k x) : Lifted k (ι x) := by
  obtain ⟨s,h⟩ := a
  exact ⟨ι s,by rw [(coverHom k).inverse,(schreier k).inverse,h,fixed_inv]⟩

theorem lift_all (k : Nat) (x : Vertex (2*k+1)) : Lifted k x := by
  induction x using Quotient.inductionOn with
  | _ w =>
    change Lifted k (vertex w)
    induction w with
    | nil => exact ⟨𝟙,by rw [vertex_empty,(coverHom k).unit,(schreier k).unit,fixed_unit]⟩
    | cons a l ih =>
      change Lifted k (vertex ([a]++l))
      rw [vertex_append]
      apply lifted_mul _ ih
      cases a with
      | a i s =>
        cases s
        · exact lifted_inv (lifted_basis k true i)
        · exact lifted_basis k true i
      | b i s =>
        cases s
        · exact lifted_inv (lifted_basis k false i)
        · exact lifted_basis k false i

theorem cover_injective (k : Nat) {x y : Vertex (2*k+1)} (e : (coverHom k).map x=(coverHom k).map y) : x=y := by
  obtain ⟨s,hs⟩ := lift_all k x
  obtain ⟨t,ht⟩ := lift_all k y
  have eq := congrArg (schreier k).map e
  rw [hs,ht] at eq
  exact congrArg Sheets.first eq

def letterCode (k : Nat) (s : Letter (2*k+1)) := if forward s then code (axis s) else back (code (axis s))

theorem code_read (k : Nat) (w : Word (2*k+1)) :
    vertex (w.flatMap (letterCode k))=(coverHom k).map (vertex w) := by
  induction w with
  | nil => exact (coverHom k).unit.symm
  | cons h w ih =>
    change vertex (letterCode k h++w.flatMap (letterCode k))=(coverHom k).map (vertex ([h]++w))
    simp only [vertex_append,(coverHom k).mult,ih,vertex_letter]
    congr 1
    have image := presented_on_standard (@embedded k) (encoded_relation k) (axis h)
    change (coverHom k).map (standard (axis h))=vertex (code (axis h)) at image
    by_cases eq : forward h=true <;> simp [signedGen,letterCode,eq,(coverHom k).inverse,image]

/-- The exact inverse homomorphism statement for the degree-two cover. -/
theorem cover_null (k : Nat) (w : Word (2*k+1)) : Null (w.flatMap (letterCode k)) ↔ Null w := by
  have one {n : Nat} (u : Word n) : Null u ↔ vertex u=𝟙 := ⟨fun h => @Quotient.sound _ (congruence n) u [] h,fun h => @Quotient.exact _ (congruence n) u [] h⟩
  rw [one,one,code_read,←(coverHom k).unit]
  exact ⟨cover_injective k,congrArg _⟩

theorem code_length (k : Nat) (s : Letter (2*k+1)) : 0<(letterCode k s).length ∧ (letterCode k s).length≤3 := by
  have len_back (w : Word (k+1)) : (back w).length=w.length := by
    induction w with | nil => rfl | cons a w ih => simp [back,ih]
  have base (q : Bool) (i : Fin (2*k+1)) : 0<(encoding k q i).length ∧ (encoding k q i).length≤3 := by
    apply block_cases (P := fun j => 0<(encoding k q j).length ∧ (encoding k q j).length≤3) ?_ ?_ ?_ i
    · cases q <;> simp [encoding,aWord]
    · intro j; simp [encoding,cWord]
    · intro j; simp [encoding,aWord,cWord,back]
  have n : 0<(code (axis s)).length ∧ (code (axis s)).length≤3 := by cases s with | a i _ => exact base true i | b i _ => exact base false i
  by_cases b : forward s=true <;> simp [letterCode,b,len_back,n]

end WellNestedWordProblem.SurfaceMCFG.Cayley
