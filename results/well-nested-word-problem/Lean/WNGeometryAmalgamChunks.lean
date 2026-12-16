import WNGeometryAmalgamLinearReduction

/-! Filling mixed words by replacing each factor block whose value is in
the common subgroup by a single letter in its neighbouring factor. -/
namespace WellNestedWordProblem.Geometry.AmalgamGrammar
open MullerSchupp.FiniteCFGAssembly WellNestedWordProblem.Geometry.Amalgam
variable {G T : Type} [Group G]

structure Chunk (ev:T→G) (S:List G) (alpha:Bool→List G) where
  side : Bool
  letters : List G
  allowed : ∀g∈letters,g∈alpha side
  text : List T
  filled : Subst (Fills id ev S) letters text

variable {ev:T→G} {S:List G} {alpha:Bool→List G}
def Chunk.val (c:Chunk ev S alpha) := value id c.letters

theorem Chunk.text_value (c:Chunk ev S alpha) : value ev c.text=c.val :=
  subst_value id ev S c.filled

def Chunk.merge (a b:Chunk ev S alpha) (same:a.side=b.side) : Chunk ev S alpha where
  side := a.side
  letters := a.letters++b.letters
  allowed g hg := by
    rcases List.mem_append.mp hg with left|right
    · exact a.allowed g left
    · rw [same]; exact b.allowed g right
  text := a.text++b.text
  filled := a.filled.append b.filled

def Chunk.flipTo (a:Chunk ev S alpha) (side:Bool) (ok:a.val∈alpha side) (t:Tiled ev S a.text) :
    Chunk ev S alpha where
  side := side
  letters := [a.val]
  allowed := by simpa using ok
  text := a.text
  filled := by
    simpa using (Subst.cons (L:=Fills id ev S) (a:=a.val) (show Fills id ev S a.val a.text from ⟨t,a.text_value⟩) Subst.nil)

private theorem occurrence {X : Type*} {w:List X} (a:X) (h:a∈w) : ∃l r,w=l++a::r := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],w,rfl⟩
    · obtain ⟨l,r,e⟩ := ih h; exact ⟨x::l,r,by simp [e]⟩

private theorem lastPiece {X : Type*} (w:List X) (h:w≠[]) : ∃l x,w=l++[x] := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    by_cases empty : w=[]
    · exact ⟨[],x,by simp [empty]⟩
    · obtain ⟨l,y,e⟩ := ih empty; exact ⟨x::l,y,by simp [e]⟩

/-- Straight-line reduction with a fixed global pool of allowed internal
values. There is no increase of the pool at successive grafts. -/
theorem mixed (H J : Subgroup G) (injects:CyclicallyReducedInjects H J)
    (ev:T→G) (S:List G) (alpha:Bool→List G)
    (part:∀i g,g∈alpha i → g∈factor H J i)
    (edge:∀i g,g∈H⊓J → g∈alpha i)
    (localParse:∀i (w:List G),(∀g∈w,g∈alpha i) → value id w∈H⊓J → Tiled id S w)
    (l:List (Chunk ev S alpha))
    (inside:value ev (l.flatMap Chunk.text)∈H⊓J) : Tiled ev S (l.flatMap Chunk.text) := by
  classical
  let C := Chunk ev S alpha
  let text (w:List C) := w.flatMap Chunk.text
  let single (c:C) (hc:c.val∈H⊓J) : Tiled ev S c.text := (localParse c.side c.letters c.allowed hc).graft c.filled
  have within (c:C) : c.val∈factor H J c.side := by
    change (c.letters.map id).prod∈factor H J c.side
    apply Subgroup.list_prod_mem
    intro g h
    exact part _ _ (c.allowed _ (by simpa using h))
  let syl (c:C) : Syllable H J := ⟨c.side,c.val,within c⟩
  have weight (w:List C) : value (fun x:Syllable H J => x.2.val) (w.map syl)=value ev (text w) := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      change c.val * value _ (w.map syl)=value ev (c.text++text w)
      rw [value_append,c.text_value,ih]
  have solve (n:Nat) (w:List C) (wn:w.length=n) (inc:value ev (text w)∈H⊓J) : Tiled ev S (text w) := by
    induction n using Nat.strong_induction_on generalizing w with
    | h n ih =>
      have reduce (l r:List C) (a b c:C) (eq:w=l++a::b::r) (unchanged:c.text=a.text++b.text) :
          Tiled ev S (text w) := by
        have shorter : (l++c::r).length<n := by rw [←wn,eq]; simp
        have same : text (l++c::r)=text w := by simp [text,eq,unchanged,List.append_assoc]
        exact same ▸ ih _ shorter _ rfl (same ▸ inc)
      by_cases short : w.length≤1
      · rcases w with _|⟨a,w⟩
        · have d := localParse false [] (by simp) (show value (id:G→G) []∈H⊓J from (H⊓J).one_mem)
          exact .empty d.vertex
        · have z : w=[] := List.eq_nil_of_length_eq_zero (by simpa using short)
          subst w
          have bound : a.val∈H⊓J := by simpa [text,←a.text_value] using inc
          simpa [text] using single a bound
      by_cases alt : w.IsChain (fun x y => x.side≠y.side)
      · have chain : (w.map syl).IsChain (fun x y => x.1≠y.1) := by
          simpa [List.isChain_map,syl] using alt
        obtain ⟨s,hs,hsd⟩ := reducible_syllable H J injects (w.map syl) (by intro e; simp at e; simp [e] at short)
          chain (weight w ▸ inc)
        obtain ⟨c,cm,rfl⟩ := List.mem_map.mp hs
        have cmem : c.val∈H⊓J := hsd
        let recolor (side:Bool) := c.flipTo side (edge side c.val cmem) (single c cmem)
        obtain ⟨l,r,eq⟩ := occurrence c cm
        rcases r with _|⟨b,r⟩
        · have non : l≠[] := by rintro rfl; simp [eq] at short
          obtain ⟨k,a,el⟩ := lastPiece l non
          exact reduce k [] a c (a.merge (recolor a.side) rfl) (by simpa [el,List.append_assoc] using eq) rfl
        · exact reduce l r c b ((recolor b.side).merge b rfl) eq rfl
      · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at alt
        push Not at alt
        obtain ⟨a,b,l,r,eq,same⟩ := alt
        exact reduce l r a b (a.merge b same) eq rfl
  exact solve l.length l rfl inside

#print axioms mixed
end WellNestedWordProblem.Geometry.AmalgamGrammar
