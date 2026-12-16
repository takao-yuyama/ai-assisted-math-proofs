import WNGraphPairTwoEdgeCuts
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E:Type}

def oneColor (c:Direction E→Bool) (b:Bool) (w:List (Direction E)) := ∀d∈w,c d=b
def switches (c:Direction E→Bool) (b:Bool) : List (Direction E)→ℕ
  | [] => 0
  | d::ds => (if b=c d then 0 else 1)+switches c (c d) ds

theorem switch_zero (c:Direction E→Bool) (b:Bool) (w:List (Direction E)) (h:switches c b w=0) : oneColor c b w := by
  induction w generalizing b with
  | nil => simp [oneColor]
  | cons a l ih =>
    by_cases e:b=c a
    · subst b
      simp only [switches,ite_true,zero_add] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · rfl
      · exact ih _ h z mem
    · simp [switches,e] at h

theorem oneColor_cons {c:Direction E→Bool} {b:Bool} {a:Direction E} {u:List (Direction E)}
    (first:c a=b) (tail:oneColor c b u) : oneColor c b (a::u) := by
  intro z h
  rcases List.mem_cons.mp h with rfl|mem
  · exact first
  · exact tail z mem

theorem one_switch (c:Direction E→Bool) (b:Bool) (w:List (Direction E)) (h:switches c b w≤1) :
    ∃u v,w=u++v ∧ oneColor c b u ∧ oneColor c (!b) v := by
  induction w generalizing b with
  | nil => exact ⟨[],[],rfl,by simp [oneColor],by simp [oneColor]⟩
  | cons a l ih =>
    by_cases e:b=c a
    · subst b
      simp [switches] at h
      obtain ⟨u,v,eq,hu,hv⟩:=ih _ h
      exact ⟨a::u,v,congrArg (List.cons a) eq,oneColor_cons rfl hu,hv⟩
    · have flip:c a= !b := by cases b <;> cases k:c a <;> simp_all
      simp [switches,e] at h
      have zero:switches c (c a) l=0 := by omega
      refine ⟨[],a::l,rfl,by simp [oneColor],oneColor_cons flip ?_⟩
      exact flip ▸ switch_zero c (c a) l zero

theorem two_switches (c:Direction E→Bool) (b:Bool) (w:List (Direction E)) (h:switches c b w≤2) :
    ∃u v r,w=u++v++r ∧ oneColor c b u ∧ oneColor c (!b) v ∧ oneColor c b r := by
  induction w generalizing b with
  | nil => exact ⟨[],[],[],rfl,by simp [oneColor],by simp [oneColor],by simp [oneColor]⟩
  | cons a l ih =>
    by_cases e:b=c a
    · subst b
      simp [switches] at h
      obtain ⟨u,v,r,eq,hu,hv,hr⟩:=ih _ h
      exact ⟨a::u,v,r,congrArg (List.cons a) eq,oneColor_cons rfl hu,hv,hr⟩
    · have flip:c a= !b := by cases b <;> cases k:c a <;> simp_all
      simp [switches,e] at h
      obtain ⟨v,r,eq,hv,hr⟩:=one_switch c (c a) l (by omega)
      exact ⟨[],a::v,r,congrArg (List.cons a) eq,by simp [oneColor],
        oneColor_cons flip (flip ▸ hv),by simpa [flip] using hr⟩

theorem linear_le_cyclic (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d)
    (first prev:Direction E) (w:List (Direction E)) : switches c (c prev) w≤turns c first prev w := by
  induction w generalizing prev with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    simpa only [switches,turns,cut,inv] using Nat.add_le_add_left (ih t) (if c prev=c t then 0 else 1)

theorem two_blocks (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d) (w:List (Direction E)) (two:changes c w≤2) :
    ∃b u v,oneColor c b u ∧ oneColor c (!b) v ∧ ∃g:FreeGroup E,eval (u++v)=g⁻¹*eval w*g := by
  cases w with
  | nil => exact ⟨true,[],[],by simp [oneColor],by simp [oneColor],1,by simp [eval]⟩
  | cons a ds =>
    have le:switches c (c a) (a::ds)≤2 := by simpa [switches] using (linear_le_cyclic c inv a a ds).trans two
    obtain ⟨u,v,r,eq,hu,hv,hr⟩:=two_switches c (c a) (a::ds) le
    refine ⟨c a,r++u,v,fun d mem=>?_ ,hv,(eval r)⁻¹,?_⟩
    · rcases List.mem_append.mp mem with h|h
      · exact hr d h
      · exact hu d h
    · rw [eq]; simp [mul_assoc]

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.two_blocks
