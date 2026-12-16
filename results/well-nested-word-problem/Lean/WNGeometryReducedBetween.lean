import WNGeometryAmalgamExtension

/-! Reduced alternating words with prescribed outer subgroups. Each
interior syllable lies outside the subgroup intersection. -/
namespace WellNestedWordProblem.Geometry.Amalgam

variable {G : Type} [Group G]

private theorem split_at_letter {α : Type} {w : List α} {x : α} (mem : x∈w) :
    ∃ s t, w = s++x::t := by
  induction w with
  | nil => contradiction
  | cons y t ih =>
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact ⟨[],t,rfl⟩
    · obtain ⟨a,b,eq⟩ := ih inTail
      exact ⟨y::a,b,by simp only [eq,List.cons_append]⟩

private theorem isolate_last {α : Type} (w : List α) (ne : w≠[]) :
    ∃ s x, w = s++[x] := by
  induction w with
  | nil => contradiction
  | cons y t ih =>
    by_cases empty : t=[]
    · exact ⟨[],y,by simp [empty]⟩
    · obtain ⟨s,x,eq⟩ := ih empty
      exact ⟨y::s,x,by simp only [eq,List.cons_append]⟩

/-- Choose a shortest representation between the outer subgroups.
An interior syllable in the intersection can be absorbed by adjacent
syllables of the other type, including at either end. -/
theorem reduced_between (A B U V : Subgroup G) (aIn : A≤U) (bIn : B≤V)
    {g : G} (spell : ∃ a ∈ U, ∃ b ∈ V, ∃ w : (A ⊔ B : Subgroup G), a*w.val*b = g) :
    ∃ (a : U) (b : V) (w : List (B×A)),
      a.val*written B A B.subtype A.subtype w*b.val = g ∧
        ∀ p ∈ w, p.1.val∉A ∧ p.2.val∉B := by
  classical
  let read := written B A B.subtype A.subtype
  have ex : ∃ n, ∃ (a : U) (b : V) (w : List (B×A)), a.val*read w*b.val = g ∧ w.length = n := by
    obtain ⟨a,ha,b,hb,z,eq⟩ := spell
    obtain ⟨w,hw⟩ := spelling A B z.val z.property
    have rw' : read w=z.val := hw
    exact ⟨w.length,⟨a,ha⟩,⟨b,hb⟩,w,by rwa [rw'],rfl⟩
  obtain ⟨a,b,w,eq,len⟩ := Nat.find_spec ex
  have shortest (a' : U) (b' : V) (w' : List (B×A)) (same : a'.val*read w'*b'.val = g) :
      w.length ≤ w'.length := by
    rw [len]
    exact Nat.find_min' ex ⟨a',b',w',same,rfl⟩
  refine ⟨a,b,w,eq,?_⟩
  intro p hp
  obtain ⟨s,t,loc⟩ := split_at_letter hp
  constructor
  · intro bad
    let inA : A := ⟨p.1.val,bad⟩
    by_cases empty : s=[]
    · have word : w = p::t := by simpa only [empty,List.nil_append] using loc
      let a' : U := a * Subgroup.inclusion aIn (inA*p.2)
      have same : a'.val*read t*b.val = g := by
        rw [←eq,word]
        simp [read,a',inA,mul_assoc]
      have shorter := shortest a' b t same
      rw [word,List.length_cons] at shorter
      omega
    · obtain ⟨q,d,split⟩ := isolate_last s empty
      have word : w = q++d::p::t := by rw [loc,split]; simp only [List.append_assoc,List.singleton_append]
      let d' : B×A := (d.1,d.2*inA*p.2)
      have same : a.val*read (q++d'::t)*b.val = g := by
        rw [←eq,word]
        simp [read,d',inA,mul_assoc]
      have shorter := shortest a b (q++d'::t) same
      rw [word] at shorter
      simp only [List.length_append,List.length_cons] at shorter
      omega
  · intro bad
    let inB : B := ⟨p.2.val,bad⟩
    cases t with
    | nil =>
      have word : w = s++[p] := loc
      let b' : V := Subgroup.inclusion bIn (p.1*inB)*b
      have same : a.val*read s*b'.val = g := by
        rw [←eq,word]
        simp [read,b',inB,mul_assoc]
      have shorter := shortest a b' s same
      rw [word,List.length_append,List.length_singleton] at shorter
      omega
    | cons d q =>
      let d' : B×A := (p.1*inB*d.1,d.2)
      have same : a.val*read (s++d'::q)*b.val = g := by
        rw [←eq,loc]
        simp [read,d',inB,mul_assoc]
      have shorter := shortest a b (s++d'::q) same
      rw [loc] at shorter
      simp only [List.length_append,List.length_cons] at shorter
      omega

end WellNestedWordProblem.Geometry.Amalgam

#print axioms WellNestedWordProblem.Geometry.Amalgam.reduced_between
