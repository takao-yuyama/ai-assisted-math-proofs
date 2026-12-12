import CesaroCFL.Bad
import CesaroCFL.Macro

/-! The context-free grammar for reverse-order red/blue matching. -/

namespace CesaroCFL

open scoped Computability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev Separated (A B : Type) := A ⊕ (Unit ⊕ B)

def leftLetter {A B : Type} (a : A) : Separated A B := .inl a

def separator {A B : Type} : Separated A B := .inr (.inl ())

def rightLetter {A B : Type} (b : B) : Separated A B := .inr (.inr b)

def separated {A B : Type} (x : List A) (z : List B) : List (Separated A B) :=
  x.map leftLetter ++ separator :: z.map rightLetter

abbrev KAlphabet := Separated Red Blue

def matchLanguage : Language KAlphabet := {w | ∃ x z, MatchesWords x z ∧ w = separated x z}

namespace MatchingGrammar

private def ra (b : Bool) : KAlphabet := leftLetter (.inl b)
private def rd (b : Bool) : KAlphabet := leftLetter (.inr b)
private def bb : KAlphabet := rightLetter (.inl ())
private def bd (b : Fin 31) : KAlphabet := rightLetter (.inr b)

private def redTail (u : List Bool) : List KAlphabet := u.map ra
private def blueTail (u : List Unit) : List KAlphabet := u.map (fun _ => bb)
private def redBlock (p : RedBlock) : List KAlphabet := redTail p.1 ++ [rd p.2]
private def blueBlock (p : BlueBlock) : List KAlphabet := blueTail p.1 ++ [bd p.2]

private def blueDone (bs : List BlueBlock) : List KAlphabet := bs.flatMap blueBlock

@[simp] private lemma redTail_cons (a : Bool) (u : List Bool) :
    redTail (a::u) = ra a :: redTail u := rfl

@[simp] private lemma blueTail_cons (u : List Unit) : blueTail (()::u) = bb :: blueTail u := rfl

private lemma blueTail_length (u : List Unit) : blueTail u = List.replicate u.length bb := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a; simp [ih, List.replicate_succ]

private lemma blueTail_replicate (n : ℕ) :
    blueTail (List.replicate n ()) = List.replicate n bb := by simp [blueTail]

private lemma separated_assemble (rs : List RedBlock) (u : List Bool)
    (bs : List BlueBlock) (v : List Unit) :
    separated (Blocks.assemble (rs,u)) (Blocks.assemble (bs,v)) =
      rs.flatMap redBlock ++ redTail u ++ [separator] ++ blueDone bs ++ blueTail v := by
  have hu : (fun x : Unit => (rightLetter (Sum.inl x) : KAlphabet)) = fun _ => bb := by
    funext x
    cases x
    rfl
  simp only [separated, Blocks.assemble, Blocks.block, redTail, blueTail,
    blueDone, List.map_flatMap, List.map_map, List.map_append, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_assoc, Function.comp_def, hu]
  rfl

private def rightTailL : Language KAlphabet := {w | ∃ u : List Unit, w = blueTail u}
private def redTailL : Language KAlphabet := {w | ∃ u : List Bool, w = redTail u}
private def doneL : Language KAlphabet := {w | ∃ bs, w = blueDone bs}
private def skipL : Language KAlphabet :=
  {w | ∃ p : RedBlock, ¬ IsDemandWord p.1 ∧ w = redBlock p}
private def baseL : Language KAlphabet :=
  {w | ∃ (u : List Bool) (bs : List BlueBlock), w = redTail u ++ [separator] ++ blueDone bs}
private def redDelimL : Language KAlphabet := {w | ∃ d : Bool, w = [rd d]}
private def blueDelimL : Language KAlphabet := {w | ∃ d : Fin 31, w = [bd d]}

private lemma singleton_star_mem {A : Type} (a : A) {w : List A} :
    w ∈ ({[a]} : Language A)∗ ↔ ∃ n, w = List.replicate n a := by
  constructor
  · rintro ⟨ws, rfl, hw⟩
    induction ws with
    | nil => exact ⟨0, rfl⟩
    | cons v vs ih =>
      have hv : v = [a] := hw v (by simp)
      obtain ⟨n, hn⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
      exact ⟨n+1, by simp [hv, hn, List.replicate_succ]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [a], ?_, fun _ hv => List.eq_of_mem_replicate hv⟩
    induction n <;> simp_all [List.replicate_succ]

private lemma isContextFree_rightTailL : rightTailL.IsContextFree := by
  have h : rightTailL = ({[bb]} : Language KAlphabet)∗ := by
    apply Language.ext
    intro w
    rw [singleton_star_mem]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.length, blueTail_length v⟩
    · rintro ⟨n, rfl⟩
      exact ⟨List.replicate n (), (blueTail_replicate n).symm⟩
  rw [h]
  exact (isContextFree_singleton _).kstar

private lemma isContextFree_finiteLetters {A B : Type} [Fintype A] (f : A → B) :
    Language.IsContextFree {w | ∃ a, w = [f a]} := by
  classical
  let F := Finset.univ.image (fun a => [f a])
  have h : (↑F : Set (List B)) = {w | ∃ a, w = [f a]} := by
    ext w
    simp [F, eq_comm]
  exact (congrArg (fun S : Set (List B) => Language.IsContextFree S) h).mp (isContextFree_coe_finset F)

private lemma flatMap_redTail (u : List Bool) : u.flatMap (fun a => [ra a]) = redTail u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

private lemma isContextFree_redTailL : redTailL.IsContextFree := by
  have h := isContextFree_redContent.flatMap (fun a => [ra a])
  have he : (List.flatMap (fun a => [ra a]) '' redContent : Set (List KAlphabet)) =
      redTailL := by
    ext w
    change (∃ u : List Bool, u ∈ redContent ∧ u.flatMap (fun a => [ra a]) = w) ↔
      ∃ u : List Bool, w = redTail u
    simp only [flatMap_redTail]
    exact ⟨fun ⟨u,_,hu⟩ => ⟨u,hu.symm⟩, fun ⟨u,hu⟩ => ⟨u,trivial,hu.symm⟩⟩
  exact (congrArg (fun L : Language KAlphabet => L.IsContextFree) he).mp h

private lemma isContextFree_skipL : skipL.IsContextFree := by
  let bad : Language KAlphabet := List.flatMap (fun a => [ra a]) '' nonDemandContent
  have h := (isContextFree_nonDemandContent.flatMap (fun a => [ra a])).mul
    (isContextFree_finiteLetters rd)
  have he : bad * redDelimL = skipL := by
    apply Language.ext
    intro w
    change (∃ u ∈ bad, ∃ v ∈ redDelimL, u ++ v = w) ↔
      ∃ p : RedBlock, ¬ IsDemandWord p.1 ∧ w = redBlock p
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨d,rfl⟩, rfl⟩
      exact ⟨(u,d),hu,by simp [redBlock, flatMap_redTail]⟩
    · rintro ⟨⟨u,d⟩, hu, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨d,rfl⟩, by simp [redBlock, flatMap_redTail]⟩
  rwa [← he]

private lemma isContextFree_doneL : doneL.IsContextFree := by
  have hb {w : List KAlphabet} : w ∈ rightTailL * blueDelimL ↔
      ∃ p : BlueBlock, w = blueBlock p := by
    constructor
    · rintro ⟨_, ⟨u,rfl⟩, _, ⟨d,rfl⟩, rfl⟩
      exact ⟨(u,d),rfl⟩
    · rintro ⟨⟨u,d⟩, rfl⟩
      exact ⟨_, ⟨u,rfl⟩, _, ⟨d,rfl⟩, rfl⟩
  have h : (rightTailL * blueDelimL)∗ = doneL := by
    apply Language.ext
    intro w
    constructor
    · rintro ⟨l,rfl,hl⟩
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons v l ih =>
        obtain ⟨p,rfl⟩ := hb.mp (hl v (by simp))
        obtain ⟨bs,hbs⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        exact ⟨p::bs,by simp [hbs,blueDone]⟩
    · rintro ⟨bs,rfl⟩
      refine ⟨bs.map blueBlock, ?_, ?_⟩
      · induction bs <;> simp_all [blueDone]
      · intro v hv
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
        exact hb.mpr ⟨p,rfl⟩
  rw [← h]
  exact (isContextFree_rightTailL.mul (isContextFree_finiteLetters bd)).kstar

private lemma isContextFree_baseL : baseL.IsContextFree := by
  have he : baseL = redTailL * ({[separator]} : Language KAlphabet) * doneL := by
    apply Language.ext
    intro w
    constructor
    · rintro ⟨u, bs, rfl⟩
      exact ⟨_, ⟨_, ⟨u,rfl⟩, _, rfl, rfl⟩, _, ⟨bs,rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨u,rfl⟩, _, rfl, rfl⟩, _, ⟨bs,rfl⟩, rfl⟩
      exact ⟨u,bs,rfl⟩
  rw [he]
  exact (isContextFree_redTailL.mul (isContextFree_singleton _)).mul isContextFree_doneL

private inductive Atom | skip | base | a | c | redDelim | blueDelim | b | bStar | blueStar
  deriving DecidableEq

private instance : Fintype Atom := ⟨{.skip,.base,.a,.c,.redDelim,.blueDelim,.b,.bStar,.blueStar},
  by intro tok; cases tok <;> decide⟩

private inductive Var | start | s | pair
  deriving DecidableEq

private def replacement : Atom → Language KAlphabet
  | .skip => skipL
  | .base => baseL
  | .a => {[ra false]}
  | .c => {[ra true]}
  | .redDelim => redDelimL
  | .blueDelim => blueDelimL
  | .b => {[bb]}
  | .bStar => rightTailL
  | .blueStar => doneL

private def rules : List (ContextFreeRule Atom Var) :=
  [⟨.start, [nt .s, t .bStar]⟩,
    ⟨.s, [t .base]⟩,
    ⟨.s, [t .skip, nt .s]⟩,
    ⟨.s, [nt .pair, t .blueDelim, t .blueStar]⟩,
    ⟨.pair, [t .redDelim, nt .s, t .bStar]⟩,
    ⟨.pair, [t .a, nt .pair, t .b]⟩,
    ⟨.pair, [t .c, nt .pair, t .b]⟩]

private def grammar : ContextFreeGrammar Atom := ⟨Var, .start, rules.toFinset⟩

private def core (rs : List RedBlock) (u : List Bool) (bs : List BlueBlock) : List KAlphabet :=
  rs.flatMap redBlock ++ redTail u ++ [separator] ++ blueDone bs

private lemma core_cons (r : RedBlock) (rs : List RedBlock) (u : List Bool) (bs : List BlueBlock) :
    core (r::rs) u bs = redBlock r ++ core rs u bs := by
  simp [core, List.append_assoc]

private lemma core_extend (r : RedBlock) (rs : List RedBlock) (u : List Bool)
    (bs cs : List BlueBlock) (b : BlueBlock) :
    core (r::rs) u (bs ++ b :: cs) =
      redBlock r ++ core rs u bs ++ blueBlock b ++ blueDone cs := by
  simp [core, blueDone, List.append_assoc]

private def coreL : Language KAlphabet :=
  {w | ∃ rs u bs, Matches capacity (requests rs) bs ∧ w = core rs u bs}

private def pairL : Language KAlphabet :=
  {w | ∃ (p : RedBlock) (v : List KAlphabet) (n : ℕ),
    v ∈ coreL ∧ p.1.length ≤ n ∧ w = redBlock p ++ v ++ List.replicate n bb}

private def model : Var → Language KAlphabet
  | .start => coreL * rightTailL
  | .s => coreL
  | .pair => pairL

private lemma requests_cons (r : RedBlock) (rs : List RedBlock) :
    requests (r::rs) = requests rs ++ (demand r).toList := by
  simp [requests, Option.toList]
  cases h : demand r <;> simp [h]

private lemma demand_none (p : RedBlock) (h : ¬IsDemandWord p.1) : demand p = none := by
  unfold demand
  exact ite_eq_right h

private lemma demand_some (p : RedBlock) (h : IsDemandWord p.1) :
    demand p = some p.1.length := by
  unfold demand
  exact ite_eq_left h

private lemma requests_of_skip (p : RedBlock) (rs : List RedBlock) (h : ¬IsDemandWord p.1) :
    requests (p::rs) = requests rs := by simp [requests_cons, demand_none p h]

private lemma requests_of_take (p : RedBlock) (rs : List RedBlock) (h : IsDemandWord p.1) :
    requests (p::rs) = requests rs ++ [p.1.length] := by simp [requests_cons, demand_some p h]

private lemma model_wrap (a : Bool) {w : List KAlphabet} (hw : w ∈ pairL) :
    ra a :: (w ++ [bb]) ∈ pairL := by
  obtain ⟨⟨u,d⟩,v,n,hv,hn,rfl⟩ := hw
  refine ⟨(a::u,d),v,n+1,hv,by simpa using Nat.succ_le_succ hn,?_⟩
  rw [List.replicate_add]
  simp [redBlock, List.append_assoc]

private lemma model_sound (r : ContextFreeRule Atom Var) (hr : r ∈ grammar.rules) :
    Macro.eval replacement model r.output ≤ model r.input := by
  change r ∈ rules.toFinset at hr
  simp only [rules, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [replacement, model]
  · intro w hw
    have h : w ∈ baseL := by simpa [replacement] using hw
    obtain ⟨u,bs,rfl⟩ := h
    exact ⟨[],u,bs,.done _,rfl⟩
  · intro w hw
    rcases (show w ∈ skipL * coreL by simpa [replacement,model] using hw) with
      ⟨_,⟨p,hp,rfl⟩,_,⟨rs,u,bs,hm,rfl⟩,rfl⟩
    exact ⟨p::rs,u,bs,by rwa [requests_of_skip p rs hp],core_cons p rs u bs |>.symm⟩
  · intro w hw
    rcases (show w ∈ pairL * (blueDelimL * doneL) by simpa [replacement,model] using hw) with
      ⟨_,⟨p,_,n,⟨rs,u,bs,hm,rfl⟩,hn,rfl⟩,_,⟨_,⟨d,rfl⟩,_,⟨cs,rfl⟩,rfl⟩,rfl⟩
    let b : BlueBlock := (List.replicate n (), d)
    have hbb : blueBlock b = List.replicate n bb ++ [bd d] := by simp [b,blueBlock,blueTail_replicate]
    have hc : p.1.length ≤ capacity b := by simpa [capacity,b] using hn
    refine ⟨p::rs,u,bs ++ b :: cs,?_,by rw [core_extend,hbb]; simp [List.append_assoc]⟩
    by_cases h : IsDemandWord p.1
    · rw [requests_of_take p rs h]
      exact hm.take_snoc hc
    · rw [requests_of_skip p rs h]
      exact hm.append_right
  · intro w hw
    rcases (show w ∈ redDelimL * (coreL * rightTailL)
        by simpa [replacement,model] using hw) with
      ⟨_, ⟨d,rfl⟩, _, ⟨v,hv,_,⟨z,rfl⟩,rfl⟩,rfl⟩
    exact ⟨([],d),v,z.length,hv,Nat.zero_le _,by simp [redBlock,redTail,blueTail_length]⟩
  · intro w hw
    rcases (show w ∈ ({[ra false]} : Language KAlphabet) * (pairL * {[bb]})
        by simpa [replacement,model] using hw) with ⟨_,rfl,_,⟨v,hv,_,rfl,rfl⟩,rfl⟩
    exact model_wrap false hv
  · intro w hw
    rcases (show w ∈ ({[ra true]} : Language KAlphabet) * (pairL * {[bb]})
        by simpa [replacement,model] using hw) with ⟨_,rfl,_,⟨v,hv,_,rfl,rfl⟩,rfl⟩
    exact model_wrap true hv

private abbrev gen (v : Var) := Macro.generated grammar replacement v

private lemma gen_pair (v : List KAlphabet) (hv : v ∈ gen .s)
    (u : List Bool) (d : Bool) (n : ℕ) :
    redBlock (u,d) ++ v ++ List.replicate (u.length+n) bb ∈ gen .pair := by
  induction u with
  | nil =>
    apply Macro.step grammar replacement (r := [t .redDelim, nt .s, t .bStar]) (by change _ ∈ rules.toFinset; decide)
    simp only [Macro.eval_t, Macro.eval_nt, Macro.eval_nil, mul_one, replacement, List.length_nil,
      zero_add]
    exact ⟨_,⟨d,rfl⟩,_,⟨v,hv,_,⟨List.replicate n (),blueTail_replicate n |>.symm⟩,rfl⟩,rfl⟩
  | cons a u ih =>
    have he : redBlock (a::u,d) ++ v ++ List.replicate ((a::u).length+n) bb =
        [ra a] ++ ((redBlock (u,d) ++ v ++ List.replicate (u.length+n) bb) ++ [bb]) := by
      have hl : (a::u).length+n = u.length+n+1 := by simp; omega
      rw [hl, List.replicate_add]
      simp [redBlock, List.append_assoc]
    rw [he]
    cases a
    · apply Macro.step grammar replacement (r := [t .a, nt .pair, t .b]) (by change _ ∈ rules.toFinset; decide)
      simp only [Macro.eval_t, Macro.eval_nt, Macro.eval_nil, mul_one, replacement]
      exact ⟨_,rfl,_,⟨_,ih,_,rfl,rfl⟩,rfl⟩
    · apply Macro.step grammar replacement (r := [t .c, nt .pair, t .b]) (by change _ ∈ rules.toFinset; decide)
      simp only [Macro.eval_t, Macro.eval_nt, Macro.eval_nil, mul_one, replacement]
      exact ⟨_,rfl,_,⟨_,ih,_,rfl,rfl⟩,rfl⟩

private lemma gen_core (rs : List RedBlock) (u : List Bool) (bs : List BlueBlock)
    (hm : Matches capacity (requests rs) bs) : core rs u bs ∈ gen .s := by
  induction rs generalizing bs with
  | nil =>
    apply Macro.step grammar replacement (r := [t .base]) (by change _ ∈ rules.toFinset; decide)
    simp only [Macro.eval_t, Macro.eval_nil, mul_one, replacement]
    exact ⟨u,bs,rfl⟩
  | cons p rs ih =>
    by_cases hp : IsDemandWord p.1
    · rw [requests_of_take p rs hp] at hm
      obtain ⟨pre,b,post,rfl,hb,hp⟩ := hm.snoc
      rw [core_extend]
      apply Macro.step grammar replacement (r := [nt .pair, t .blueDelim, t .blueStar])
        (by change _ ∈ rules.toFinset; decide)
      simp only [Macro.eval_nt, Macro.eval_t, Macro.eval_nil, mul_one, replacement]
      refine ⟨redBlock p ++ core rs u pre ++ List.replicate b.1.length bb,
        ?_, [bd b.2] ++ blueDone post, ⟨_,⟨b.2,rfl⟩,_,⟨post,rfl⟩,rfl⟩, ?_⟩
      · change p.1.length ≤ b.1.length at hb
        simpa only [Nat.add_sub_of_le hb] using
          gen_pair _ (ih pre hp) p.1 p.2 (b.1.length-p.1.length)
      · simp [blueBlock,blueTail_length,List.append_assoc]
    · rw [requests_of_skip p rs hp] at hm
      rw [core_cons]
      apply Macro.step grammar replacement (r := [t .skip, nt .s]) (by change _ ∈ rules.toFinset; decide)
      simp only [Macro.eval_t, Macro.eval_nt, Macro.eval_nil, mul_one, replacement]
      exact ⟨_,⟨p,hp,rfl⟩,_,ih bs hm,rfl⟩

private theorem generated_eq_model_start : gen .start = model .start := by
  apply le_antisymm (Macro.generated_le grammar replacement model model_sound .start)
  rintro w ⟨_,⟨rs,u,bs,hm,rfl⟩,s,hs,rfl⟩
  apply Macro.step grammar replacement (r := [nt .s, t .bStar]) (by change _ ∈ rules.toFinset; decide)
  simp only [Macro.eval_nt, Macro.eval_t, Macro.eval_nil, mul_one, replacement]
  exact ⟨_,gen_core rs u bs hm,s,hs,rfl⟩

private theorem model_start_eq : model .start = matchLanguage := by
  apply Language.ext
  intro w
  constructor
  · rintro ⟨_,⟨rs,u,bs,hm,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    refine ⟨Blocks.assemble (rs,u),Blocks.assemble (bs,v), ?_, ?_⟩
    · simpa [MatchesWords] using hm
    · rw [separated_assemble]
      simp [core]
  · rintro ⟨x,z,hm,rfl⟩
    have hx := Blocks.assemble_split x
    have hz := Blocks.assemble_split z
    rcases hr : Blocks.split x with ⟨rs,u⟩
    rcases hb : Blocks.split z with ⟨bs,v⟩
    rw [hr] at hx
    rw [hb] at hz
    have he : Matches capacity (requests rs) bs := by simpa [MatchesWords,hr,hb] using hm
    rw [← hx, ← hz, separated_assemble]
    exact ⟨core rs u bs,⟨rs,u,bs,he,rfl⟩,blueTail v,⟨v,rfl⟩,rfl⟩

end MatchingGrammar

theorem isContextFree_matchLanguage : matchLanguage.IsContextFree := by
  open MatchingGrammar in
  rw [← model_start_eq, ← generated_eq_model_start]
  apply Macro.isContextFree_generated
  intro tok
  cases tok with
  | skip => exact isContextFree_skipL
  | base => exact isContextFree_baseL
  | a | c | b => exact isContextFree_singleton _
  | redDelim => exact isContextFree_finiteLetters rd
  | blueDelim => exact isContextFree_finiteLetters bd
  | bStar => exact isContextFree_rightTailL
  | blueStar => exact isContextFree_doneL

end CesaroCFL
