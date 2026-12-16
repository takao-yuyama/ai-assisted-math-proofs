import KSPositions

namespace TreeAdjoiningLanguages.KSObstruction

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem left_closed {i x y j k l : Position} (hi : Located i) (hx : Located x)
    (hy : Located y) (hj : Located j) (hk : Located k) (hl : Located l)
    (o1 : Ordered i x x y) (o2 : Ordered y j k l)
    (b1 : Balanced i x x y) (b2 : Balanced y j k l) (bp : Balanced i j k l)
    (p : Blocked i j k l) : Blocked i x x y ∨ Blocked y j k l := by
  apply Classical.byContradiction
  intro no
  rcases o1 with ⟨hix, _, hxy⟩
  rcases o2 with ⟨hyj, hjk, hkl⟩
  simp only [Balanced,Blocked,amount] at b1 b2 bp p no
  -- Classify the four parent cuts first. Balance and the blocking condition
  -- discard most combinations before the two child cuts are examined.
  rcases hi with ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hj hk hl hx hy; omega) | skip
  all_goals rcases hj with ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hk hl hx hy; omega) | skip
  all_goals rcases hk with ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hl hx hy; omega) | skip
  all_goals rcases hl with ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hx hy; omega) | skip
  all_goals rcases hx with ⟨lox,hix,ea,eb,ec⟩ | ⟨lox,hix,ea,eb,ec⟩ | ⟨lox,hix,ea,eb,ec⟩ | ⟨lox,hix,ea,eb,ec⟩ | ⟨lox,hix,ea,eb,ec⟩ | ⟨lox,hix,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hy; omega) | skip
  all_goals rcases hy with ⟨loy,hiy,ea,eb,ec⟩ | ⟨loy,hiy,ea,eb,ec⟩ | ⟨loy,hiy,ea,eb,ec⟩ | ⟨loy,hiy,ea,eb,ec⟩ | ⟨loy,hiy,ea,eb,ec⟩ | ⟨loy,hiy,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no ; omega) | skip
  all_goals omega

end TreeAdjoiningLanguages.KSObstruction
