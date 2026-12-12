import CesaroCFL.MatchingGrammar
import CesaroCFL.Alphabet

/-! The two context-free substitutions that yield the 512-letter input language. -/

namespace CesaroCFL

open scoped Computability

set_option backward.isDefEq.respectTransparency false

namespace Brackets

def balancedLanguage (L R : Type) : Language (L ⊕ R) := {w | Balanced w}

theorem isContextFree_balancedLanguage {L R : Type} [Fintype L] [Fintype R] :
    (balancedLanguage L R).IsContextFree := by
  classical
  let rule (p : R × L) : ContextFreeRule (L ⊕ R) Unit :=
    ⟨(), [t (.inr p.1), nt (), t (.inl p.2), nt ()]⟩
  let G : ContextFreeGrammar (L ⊕ R) :=
    ⟨Unit, (), insert ⟨(),[]⟩ (Finset.univ.image rule)⟩
  let S : Unit → Language (L ⊕ R) := fun _ => balancedLanguage L R
  refine ⟨G, Language.ext fun w => ⟨?_, ?_⟩⟩
  · intro hw
    apply from_le G S ?_ () hw
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rintro _ rfl
      exact Balanced.nil
    · obtain ⟨⟨o,c⟩,_,rfl⟩ := Finset.mem_image.mp hr
      simp only [rule, yields_t, yields_nt, yields_nil, mul_one]
      rintro _ ⟨_,rfl,_,⟨_,hv,_,⟨_,rfl,_,hw,rfl⟩,rfl⟩,rfl⟩
      exact Balanced.pair o c hv hw
  · intro hw
    change Balanced w at hw
    induction hw with
    | nil => exact step_of_mem G (r := []) (Finset.mem_insert_self ..) rfl
    | pair o c _ _ ihv ihw =>
      apply step_of_mem G (r := (rule (o,c)).output)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (o,c))))
      simp only [rule, yields_t, yields_nt, yields_nil, mul_one]
      exact ⟨_,rfl,_,⟨_,ihv,_,⟨_,rfl,_,ihw,rfl⟩,rfl⟩,rfl⟩

end Brackets

private lemma isContextFree_map {A B : Type} [Fintype A] {L : Language A}
    (hL : L.IsContextFree) (f : A → B) : (Language.map f L).IsContextFree := by
  have hf : List.flatMap (fun a => [f a]) = List.map f := by
    funext w
    induction w <;> simp_all
  have h := hL.flatMap (fun a => [f a])
  rw [hf] at h
  exact h

private lemma isContextFree_letters {A B : Type} [Fintype A] (p : A → Prop) (f : A → B) :
    Language.IsContextFree {w | ∃ a, p a ∧ w = [f a]} := by
  classical
  let F := (Finset.univ.filter p).image (fun a => [f a])
  have h : (↑F : Set (List B)) = {w | ∃ a, p a ∧ w = [f a]} := by
    ext w
    simp [F, eq_comm]
  exact (congrArg (fun S : Set (List B) => Language.IsContextFree S) h).mp (isContextFree_coe_finset F)

private lemma substWord_map {A B C : Type} (f : A → B) (H : B → Language C) (w : List A) :
    substWord H (w.map f) = substWord (H ∘ f) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih, Function.comp_def]

private def segment {A B C : Type} (print : A → List B) (label : A → C)
    (c : C) : Language B := {w | ∃ a, label a = c ∧ w = print a}

private lemma substWord_segment {A B C : Type} (print : A → List B) (label : A → C)
    (cs : List C) (w : List B) :
    w ∈ substWord (segment print label) cs ↔
      ∃ l : List A, l.map label = cs ∧ w = l.flatMap print := by
  induction cs generalizing w with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨[],rfl,rfl⟩
    · rintro ⟨_ | ⟨a,l⟩,h,rfl⟩
      · rfl
      · cases h
  | cons c cs ih =>
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,_,ht,rfl⟩
      obtain ⟨l,hl,rfl⟩ := (ih _).mp ht
      exact ⟨a::l,by simp [ha,hl],rfl⟩
    · rintro ⟨_ | ⟨a,l⟩,h,rfl⟩
      · cases h
      · have h' := List.cons.inj h
        exact ⟨print a,⟨a,h'.1,rfl⟩,_, (ih _).mpr ⟨l,h'.2,rfl⟩,rfl⟩

private lemma substWord_separated {A B C : Type} (H : Separated A B → Language C)
    (x : List A) (z : List B) :
    substWord H (separated x z) =
      substWord (H ∘ leftLetter) x * (H separator * substWord (H ∘ rightLetter) z) := by
  unfold separated
  rw [substWord_append, substWord_map, substWord_cons, substWord_map]

namespace Brackets

private def afterCloses (L R : Type) : Language (L ⊕ R) :=
  {w | ∃ (d : Dyck L R) (os : List (R × Dyck L R)),
    w = d.val ++ os.flatMap encodeOpen}

private theorem isContextFree_afterCloses {L R : Type} [Fintype L] [Fintype R] :
    (afterCloses L R).IsContextFree := by
  let O : Language (L ⊕ R) := {w | ∃ o : R, w = [Sum.inr o]}
  let D := balancedLanguage L R
  have hopen {w : List (L ⊕ R)} : w ∈ O * D ↔
      ∃ p : R × Dyck L R, w = encodeOpen p := by
    constructor
    · rintro ⟨_,⟨o,rfl⟩,d,hd,rfl⟩; exact ⟨(o,⟨d,hd⟩),rfl⟩
    · rintro ⟨⟨o,d⟩, rfl⟩; exact ⟨_,⟨o,rfl⟩,d.val,d.property,rfl⟩
  have hs {w : List (L ⊕ R)} : w ∈ (O * D)∗ ↔
      ∃ os : List (R × Dyck L R), w = os.flatMap encodeOpen := by
    constructor
    · rintro ⟨ws,rfl,hw⟩
      induction ws with
      | nil => exact ⟨[],rfl⟩
      | cons v vs ih =>
        obtain ⟨p,rfl⟩ := hopen.mp (hw v (by simp))
        obtain ⟨os,hos⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
        exact ⟨p::os,by simp [hos]⟩
    · rintro ⟨os,rfl⟩
      refine ⟨os.map encodeOpen,?_,?_⟩
      · induction os <;> simp_all
      · intro v hv
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
        exact hopen.mpr ⟨p,rfl⟩
  have he : afterCloses L R = D * (O * D)∗ := by
    apply Language.ext
    intro w
    constructor
    · rintro ⟨d,os,rfl⟩
      exact ⟨d.val,d.property,_,hs.mpr ⟨os,rfl⟩,rfl⟩
    · rintro ⟨d,hd,_,hz,rfl⟩
      obtain ⟨os,rfl⟩ := hs.mp hz
      exact ⟨⟨d,hd⟩,os,rfl⟩
  rw [he]
  have ho : O.IsContextFree := by
    have h := isContextFree_letters (fun _ : R => True) (Sum.inr : R → L ⊕ R)
    simpa [O] using h
  exact isContextFree_balancedLanguage.mul (ho.mul isContextFree_balancedLanguage).kstar

private lemma isContextFree_closeSegment {L R A : Type} [Fintype L] [Fintype R]
    (f : L → A) (a : A) :
    (segment encodeClose (fun p : Dyck L R × L => f p.2) a).IsContextFree := by
  let C : Language (L ⊕ R) := {w | ∃ c : L, f c = a ∧ w = [Sum.inl c]}
  have h : segment encodeClose (fun p : Dyck L R × L => f p.2) a =
      balancedLanguage L R * C := by
    apply Language.ext
    intro w
    constructor
    · rintro ⟨⟨d,c⟩,hc,rfl⟩
      exact ⟨d.val,d.property,_,⟨c,hc,rfl⟩,rfl⟩
    · rintro ⟨v,hv,_,⟨c,hc,rfl⟩,rfl⟩
      exact ⟨(⟨v,hv⟩,c),hc,rfl⟩
  rw [h]
  exact isContextFree_balancedLanguage.mul (isContextFree_letters _ _)

private lemma isContextFree_openSegment {L R A : Type} [Fintype L] [Fintype R]
    (f : R → A) (a : A) :
    (segment encodeOpen (fun p : R × Dyck L R => f p.1) a).IsContextFree := by
  let C : Language (L ⊕ R) := {w | ∃ c : R, f c = a ∧ w = [Sum.inr c]}
  have h : segment encodeOpen (fun p : R × Dyck L R => f p.1) a =
      C * balancedLanguage L R := by
    apply Language.ext
    intro w
    constructor
    · rintro ⟨⟨c,d⟩,hc,rfl⟩
      exact ⟨_,⟨c,hc,rfl⟩,d.val,d.property,rfl⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,v,hv,rfl⟩
      exact ⟨(c,⟨v,hv⟩),hc,rfl⟩
  rw [h]
  exact (isContextFree_letters _ _).mul isContextFree_balancedLanguage

end Brackets

def intermediateLanguage : Language (Separated Inner Blue) :=
  {w | ∃ y z, MatchesWords (Brackets.unmatchedCloses y) z ∧ w = separated y z}

namespace InputGrammar

open Brackets

private def innerSub : KAlphabet → Language (Separated Inner Blue)
  | .inl a => segment (fun p : Dyck Red Red × Red => (encodeClose p).map leftLetter)
      Prod.snd a
  | .inr (.inl _) =>
    {w | ∃ (d : Dyck Red Red) (os : List (Red × Dyck Red Red)),
      w = (d.val ++ os.flatMap encodeOpen).map leftLetter ++ [separator]}
  | .inr (.inr b) => {[rightLetter b]}

private theorem isContextFree_innerSub (a : KAlphabet) : (innerSub a).IsContextFree := by
  rcases a with a | (⟨⟩ | b)
  · have h := isContextFree_map (Brackets.isContextFree_closeSegment (L := Red) (R := Red) id a)
      (leftLetter : Inner → Separated Inner Blue)
    have he : innerSub (.inl a) =
        Language.map leftLetter (segment encodeClose (fun p : Dyck Red Red × Red => p.2) a) := by
      apply Language.ext
      intro w
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨encodeClose p,⟨p,hp,rfl⟩,rfl⟩
      · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
        exact ⟨p,hp,rfl⟩
    rw [he]
    exact h
  · have he : innerSub (separator : KAlphabet) =
        Language.map leftLetter (Brackets.afterCloses Red Red) * {[separator]} := by
      apply Language.ext
      intro w
      constructor
      · rintro ⟨d,os,rfl⟩
        exact ⟨_,⟨_,⟨d,os,rfl⟩,rfl⟩,_,rfl,rfl⟩
      · rintro ⟨_,⟨_,⟨d,os,rfl⟩,rfl⟩,_,rfl,rfl⟩
        exact ⟨d,os,rfl⟩
    rw [show Sum.inr (Sum.inl ()) = (separator : KAlphabet) from rfl, he]
    exact (isContextFree_map Brackets.isContextFree_afterCloses leftLetter).mul (isContextFree_singleton _)
  · exact isContextFree_singleton _

private lemma inner_blue (z : List Blue) :
    substWord (innerSub ∘ rightLetter) z = {z.map rightLetter} := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [substWord_cons, ih]
    apply Language.ext
    intro w
    change (∃ u : List (Separated Inner Blue), u = [rightLetter b] ∧
      ∃ v : List (Separated Inner Blue), v = z.map rightLetter ∧ u ++ v = w) ↔
      w = rightLetter b :: z.map rightLetter
    simp [eq_comm]

private lemma inner_eq : substitute matchLanguage innerSub = intermediateLanguage := by
  apply Language.ext
  intro w
  have hleft (x : List Red) (v : List (Separated Inner Blue)) :
      v ∈ substWord (innerSub ∘ leftLetter) x ↔
        ∃ cs : List (Dyck Red Red × Red), cs.map Prod.snd = x ∧
          v = (cs.flatMap encodeClose).map leftLetter := by
    change v ∈ substWord (segment (fun p : Dyck Red Red × Red =>
      (encodeClose p).map leftLetter) Prod.snd) x ↔ _
    rw [substWord_segment]
    simp only [List.map_flatMap]
  constructor
  · rintro ⟨_,⟨x,z,hxz,rfl⟩,hw⟩
    rw [substWord_separated, inner_blue] at hw
    obtain ⟨v,hv,_,⟨_,⟨d,os,rfl⟩,_,rfl,rfl⟩,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨cs,rfl,rfl⟩ := (hleft _ _).mp hv
    refine ⟨assemble (cs,d,os),z,?_,?_⟩
    · simpa [unmatchedCloses] using hxz
    · simp [assemble,separated,List.map_append,List.append_assoc]
  · rintro ⟨y,z,hyz,rfl⟩
    rcases hsplit : split y with ⟨cs,d,os⟩
    have hy : y = assemble (cs,d,os) := by simpa only [hsplit] using (assemble_split y).symm
    rw [hy] at hyz ⊢
    rw [show unmatchedCloses (assemble (cs,d,os)) = cs.map Prod.snd by simp [unmatchedCloses]] at hyz
    refine ⟨separated (cs.map Prod.snd) z,⟨_,_,hyz,rfl⟩,?_⟩
    rw [substWord_separated,inner_blue]
    exact ⟨_,(hleft _ _).mpr ⟨cs,rfl,rfl⟩,_,⟨_,⟨d,os,rfl⟩,_,rfl,rfl⟩,
      by simp [separated,assemble,List.map_append,List.append_assoc]⟩

private def outerSub : Separated Inner Blue → Language Input
  | .inl a => segment encodeClose (fun p : Dyck (Inner × Blue) (Blue × Inner) ×
      (Inner × Blue) => p.2.1) a
  | .inr (.inl _) => balancedLanguage _ _
  | .inr (.inr b) => segment encodeOpen (fun p : (Blue × Inner) ×
      Dyck (Inner × Blue) (Blue × Inner) => p.1.1) b

private theorem isContextFree_outerSub (a : Separated Inner Blue) : (outerSub a).IsContextFree := by
  rcases a with a | (⟨⟩ | b)
  · exact Brackets.isContextFree_closeSegment Prod.fst a
  · exact isContextFree_balancedLanguage
  · exact Brackets.isContextFree_openSegment Prod.fst b

private lemma outer_eq : substitute intermediateLanguage outerSub = inputLanguage := by
  apply Language.ext
  intro w
  constructor
  · rintro ⟨_,⟨y,z,hyz,rfl⟩,hw⟩
    rw [substWord_separated] at hw
    obtain ⟨v,hv,_,⟨d,hd,v',hv',rfl⟩,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨cs,rfl,rfl⟩ := (substWord_segment encodeClose
      (fun p : Dyck (Inner × Blue) (Blue × Inner) × (Inner × Blue) => p.2.1) y v).mp hv
    obtain ⟨os,rfl,rfl⟩ := (substWord_segment encodeOpen
      (fun p : (Blue × Inner) × Dyck (Inner × Blue) (Blue × Inner) => p.1.1) z v').mp hv'
    have ha : cs.flatMap encodeClose ++ (d ++ os.flatMap encodeOpen) =
        assemble (cs,⟨d,hd⟩,os) := by simp [assemble,List.append_assoc]
    change MatchesWords _ _
    rw [ha]
    simpa [unmatchedCloses, unmatchedOpens, List.map_map, Function.comp_def] using hyz
  · intro hw
    change MatchesWords _ _ at hw
    rcases hsplit : split w with ⟨cs,d,os⟩
    have he : w = assemble (cs,d,os) := by simpa only [hsplit] using (assemble_split w).symm
    rw [he] at hw ⊢
    let y := cs.map (fun p => p.2.1)
    let z := os.map (fun p => p.1.1)
    have hz : MatchesWords (unmatchedCloses y) z := by
      simpa [unmatchedCloses, unmatchedOpens, y, z, List.map_map, Function.comp_def] using hw
    refine ⟨separated y z, ⟨y,z,hz,rfl⟩, ?_⟩
    rw [substWord_separated]
    exact ⟨_,(substWord_segment encodeClose
      (fun p : Dyck (Inner × Blue) (Blue × Inner) × (Inner × Blue) => p.2.1) y _).mpr
        ⟨cs,rfl,rfl⟩,
      _,⟨d.val,d.property,_,(substWord_segment encodeOpen
        (fun p : (Blue × Inner) × Dyck (Inner × Blue) (Blue × Inner) => p.1.1) z _).mpr
          ⟨os,rfl,rfl⟩,rfl⟩,
      by simp [assemble,List.append_assoc]⟩

end InputGrammar

theorem isContextFree_inputLanguage : inputLanguage.IsContextFree := by
  open InputGrammar in
  rw [← outer_eq, ← inner_eq]
  exact (isContextFree_matchLanguage.substitute _ isContextFree_innerSub).substitute _ isContextFree_outerSub

end CesaroCFL
