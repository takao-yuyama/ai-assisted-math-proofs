import KSPositions

namespace TreeAdjoiningLanguages.KSObstruction

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem right_closed {i j k x y l : Position} (hi : Located i) (hj : Located j)
    (hk : Located k) (hx : Located x) (hy : Located y) (hl : Located l)
    (o1 : Ordered i j k x) (o2 : Ordered x y y l)
    (b1 : Balanced i j k x) (b2 : Balanced x y y l) (bp : Balanced i j k l)
    (p : Blocked i j k l) : Blocked i j k x ∨ Blocked x y y l := by
  apply Classical.byContradiction
  intro no
  rcases o1 with ⟨hij, hjk, hkx⟩
  rcases o2 with ⟨hxy, _, hyl⟩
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
