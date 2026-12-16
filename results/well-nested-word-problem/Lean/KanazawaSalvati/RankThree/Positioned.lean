import KanazawaSalvati.Combinatorial
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-!
Pull back the ordinary rules along a map on letters. In particular one may
label every root letter by its own index, then follow those original indices
through every node of the derivation.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open List

variable {X Y : Type*}

def mapTuple (f : X → Y) (ws : WellNestedMCFG.Tuple X) : WellNestedMCFG.Tuple Y := ws.map (List.map f)

@[simp] theorem mapTuple_nil (f : X → Y) : mapTuple f [] = [] := rfl

@[simp] theorem mapTuple_cons (f : X → Y) (w : WellNestedMCFG.Word X) (ws : WellNestedMCFG.Tuple X) :
    mapTuple f (w :: ws) = w.map f :: mapTuple f ws := rfl

@[simp] theorem mapTuple_append (f : X → Y) (us vs : WellNestedMCFG.Tuple X) :
    mapTuple f (us ++ vs) = mapTuple f us ++ mapTuple f vs := List.map_append

@[simp] theorem mapTuple_flatten (f : X → Y) (ws : WellNestedMCFG.Tuple X) :
    (mapTuple f ws).flatten = ws.flatten.map f := by simp [mapTuple]

@[simp] theorem mapTuple_length (f : X → Y) (ws : WellNestedMCFG.Tuple X) :
    (mapTuple f ws).length = ws.length := List.length_map _

def mapSides (f : X → Y) (sides : Sides X) : Sides Y :=
  sides.map (fun (l, r) => (l.map f, r.map f))

@[simp] theorem mapSides_length (f : X → Y) (sides : Sides X) :
    (mapSides f sides).length = sides.length := List.length_map _

@[simp] theorem map_sideWord (f : X → Y) (sides : Sides X) :
    (sideWord sides).map f = sideWord (mapSides f sides) := by
  induction sides with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨l,r⟩ := hd
    simp only [sideWord, mapSides] at ih
    cases l <;> cases r <;> simp [mapSides, sideWord, ih]

private theorem pullback_flatten (f : X → Y) (us : WellNestedMCFG.Tuple Y) (z : WellNestedMCFG.Word X)
    (h : z.map f = us.flatten) :
    ∃ zs, zs.flatten = z ∧ mapTuple f zs = us := by
  induction us generalizing z with
  | nil =>
    have hz := List.map_eq_nil_iff.mp h
    exact ⟨[], hz.symm, rfl⟩
  | cons u us ih =>
    rw [List.flatten_cons] at h
    obtain ⟨a,b,rfl,ha,hb⟩ := List.map_eq_append_iff.mp h
    obtain ⟨zs,hzs,hr⟩ := ih b hb
    exact ⟨a::zs, by simp [hzs], by simp [ha,hr]⟩

theorem pullback_regroup (f : X → Y) {us vs : WellNestedMCFG.Tuple Y} (h : Regroup us vs)
    (zs : WellNestedMCFG.Tuple X) (he : mapTuple f zs = vs) :
    ∃ ws, mapTuple f ws = us ∧ Regroup ws zs := by
  induction h generalizing zs with
  | nil =>
    have hz : zs = [] := List.map_eq_nil_iff.mp he
    subst zs
    exact ⟨[],rfl,.nil⟩
  | @cons front tail out h ih =>
    cases zs with
    | nil => simp at he
    | cons z zs =>
      obtain ⟨hz,ht⟩ : z.map f = front.flatten ∧ mapTuple f zs = out := List.cons.inj he
      obtain ⟨ws,hflat,hmap⟩ := pullback_flatten f front z hz
      obtain ⟨ts,hmap',hreg⟩ := ih zs ht
      exact ⟨ws++ts, by simp [hmap,hmap'], hflat ▸ Regroup.cons ws hreg⟩

private theorem pullback_option (f : X → Y) (o : Option Y) (z : WellNestedMCFG.Word X)
    (h : z.map f = o.toList) :
    ∃ p : Option X, p.map f = o ∧ p.toList = z := by
  cases o with
  | none =>
    have hz := List.map_eq_nil_iff.mp h
    exact ⟨none,rfl,hz.symm⟩
  | some a =>
    cases z with
    | nil => simp at h
    | cons b z =>
      simp only [List.map_cons, Option.toList, List.cons.injEq, List.map_eq_nil_iff] at h
      exact ⟨some b, congrArg some h.1, by simp [h.2]⟩

theorem pullback_surround (f : X → Y) (sides : Sides Y) (ws : WellNestedMCFG.Tuple Y)
    (hs : sides.length = ws.length) (zs : WellNestedMCFG.Tuple X) (he : mapTuple f zs = surround sides ws) :
    ∃ sides' ws', mapSides f sides' = sides ∧ mapTuple f ws' = ws ∧ surround sides' ws' = zs := by
  induction sides generalizing ws zs with
  | nil =>
    have hw : ws = [] := List.length_eq_zero_iff.mp hs.symm
    have hz : zs = [] := List.map_eq_nil_iff.mp he
    subst ws
    subst zs
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons side sides ih =>
    obtain ⟨l,r⟩ := side
    cases ws with
    | nil => simp at hs
    | cons w ws =>
      cases zs with
      | nil => simp [surround] at he
      | cons z zs =>
        have ⟨hz,ht⟩ : z.map f = l.toList ++ w ++ r.toList ∧
            mapTuple f zs = surround sides ws := List.cons.inj he
        rw [List.append_assoc] at hz
        obtain ⟨left,rest,hr,hl,hmr⟩ := List.map_eq_append_iff.mp hz
        obtain ⟨mid,right,hsplit,hm,hh⟩ := List.map_eq_append_iff.mp hmr
        obtain ⟨lp,hlp,hleft⟩ := pullback_option f l left hl
        obtain ⟨rp,hrp,hright⟩ := pullback_option f r right hh
        obtain ⟨sides',ws',hs',hw',ht'⟩ := ih ws (by simpa using hs) zs ht
        refine ⟨(lp,rp)::sides',mid::ws', ?_, ?_, ?_⟩
        · simp only [mapSides, List.map_cons, hlp, hrp, List.cons.injEq, true_and]
          exact hs'
        · simp [hm, hw']
        · simp [surround, hleft, hright, ht', hr, hsplit, List.append_assoc]

theorem pullback_insertTuple (f : X → Y) {u v : WellNestedMCFG.Tuple Y} (i : ℕ) (hi : i ≤ u.length)
    (zs : WellNestedMCFG.Tuple X) (he : mapTuple f zs = insertTuple u v i) :
    ∃ us vs, mapTuple f us = u ∧ mapTuple f vs = v ∧ zs = insertTuple us vs i := by
  unfold insertTuple at he
  rw [List.append_assoc] at he
  obtain ⟨p,t,rfl,hp,ht⟩ := List.map_eq_append_iff.mp he
  obtain ⟨q,s,rfl,hq,hs⟩ := List.map_eq_append_iff.mp ht
  have hlen : p.length = i := by
    have h := congrArg List.length hp
    simpa [List.length_take, min_eq_left hi] using h
  refine ⟨p++s,q,by rw [mapTuple_append]; exact (congrArg₂ List.append hp hs).trans (List.take_append_drop _ _),hq,?_⟩
  simp [insertTuple, ← hlen, List.append_assoc]

theorem pullback_closure (f : X → Y) {M : WellNestedMCFG.Language Y} {r : ℕ} {ws : WellNestedMCFG.Tuple Y}
    (h : TupleClosure M r ws) (zs : WellNestedMCFG.Tuple X) (he : mapTuple f zs = ws) :
    TupleClosure {z | z.map f ∈ M} r zs := by
  induction h generalizing zs with
  | empty =>
    have hm : zs = replicate r [] := by
      have hel := congrArg List.length he
      have hlen : zs.length = r := by simpa using hel
      rw [← hlen]
      apply List.eq_replicate_of_mem
      intro z hz
      have hi : z.map f ∈ mapTuple f zs := List.mem_map_of_mem hz
      rw [he] at hi
      exact List.map_eq_nil_iff.mp (List.eq_of_mem_replicate hi)
    exact hm ▸ .empty
  | letter sides h hs hm ih =>
    obtain ⟨sides',ws',hs',hw',hz'⟩ := pullback_surround f sides _ (hs.trans h.arity.symm) zs he
    rw [← hz']
    exact .letter sides' (ih ws' hw') (by simpa using congrArg List.length hs' |>.trans hs)
      (by simpa only [Set.mem_ofPred_eq, map_sideWord, hs'] using hm)
  | binary i hu hv hi hreg hout ihu ihv =>
    obtain ⟨parts,hparts,hr⟩ := pullback_regroup f hreg zs he
    obtain ⟨us,vs,hu',hv',hp⟩ := pullback_insertTuple f i (hi.trans_eq hu.arity.symm) parts hparts
    exact .binary i (ihu us hu') (ihv vs hv') hi (hp ▸ hr)
      (by simpa using (congrArg List.length he).trans hout)

theorem positioned_root {w : WellNestedMCFG.Word Letter} {r : ℕ} (hw : w ∈ concatA r) :
    ∃ ws : WellNestedMCFG.Tuple (Fin w.length), ws.flatten = List.finRange w.length ∧
      TupleClosure {z | (z.map w.get).Perm [0, 1, 2]} r ws := by
  obtain ⟨us,hu,hflat⟩ := hw
  have hf : (List.finRange w.length).map w.get = us.flatten := by
    rw [hflat, List.map_get_finRange]
  obtain ⟨ws,hws,hmap⟩ := pullback_flatten w.get us (List.finRange w.length) hf
  exact ⟨ws,hws,pullback_closure w.get hu ws hmap⟩

theorem input_infix_of_regroup {Z : Type*} {ws zs : WellNestedMCFG.Tuple Z} (hr : Regroup ws zs)
    {u : WellNestedMCFG.Word Z} (hu : u ∈ ws) : ∃ z ∈ zs, u <:+: z := by
  induction hr with
  | nil => simp at hu
  | @cons front tail result hh ih =>
    rcases List.mem_append.mp hu with h | h
    · exact ⟨front.flatten, by simp, List.infix_of_mem_flatten h⟩
    · obtain ⟨z,hz,huz⟩ := ih h
      exact ⟨z,by simp [hz],huz⟩

theorem child_infix_of_surround {Z : Type*} {sides : Sides Z} {ws : WellNestedMCFG.Tuple Z}
    (hs : sides.length = ws.length) {u : WellNestedMCFG.Word Z} (hu : u ∈ ws) :
    ∃ z ∈ surround sides ws, u <:+: z := by
  induction sides generalizing ws with
  | nil =>
    have hnil : ws = [] := List.length_eq_zero_iff.mp hs.symm
    simp [hnil] at hu
  | cons head sides ih =>
    obtain ⟨l,r⟩ := head
    cases ws with
    | nil => simp at hu
    | cons w ws =>
      rcases List.mem_cons.mp hu with rfl | h
      · exact ⟨_, List.mem_cons_self, ⟨l.toList,r.toList,by simp [List.append_assoc]⟩⟩
      · obtain ⟨z,hz,hin⟩ := ih (by simpa using hs) h
        exact ⟨z,by simp [surround,hz],hin⟩

theorem flatten_surround_sublist {Z : Type*} {sides : Sides Z} {ws : WellNestedMCFG.Tuple Z}
    (hs : sides.length = ws.length) : ws.flatten.Sublist (surround sides ws).flatten := by
  induction sides generalizing ws with
  | nil => have : ws = [] := List.length_eq_zero_iff.mp hs.symm; simp [this]
  | cons head sides ih =>
    obtain ⟨l,r⟩ := head
    cases ws with
    | nil => simp at hs
    | cons w ws =>
      have hh : w.Sublist (l.toList ++ w ++ r.toList) :=
        (List.sublist_append_left w r.toList).trans
          ((List.sublist_append_right l.toList w).append_right r.toList)
      exact hh.append (ih (by simpa using hs))

end WellNestedWordProblem.MCFG.RankThree
