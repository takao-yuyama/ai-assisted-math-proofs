import KSPositions

namespace TreeAdjoiningLanguages.KSObstruction

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem wrap_closed {i h j k q l : Position} (hi : Located i) (hh : Located h)
    (hj : Located j) (hk : Located k) (hq : Located q) (hl : Located l)
    (o1 : Ordered i h q l) (o2 : Ordered h j k q)
    (b1 : Balanced i h q l) (b2 : Balanced h j k q) (bp : Balanced i j k l)
    (p : Blocked i j k l) : Blocked i h q l ∨ Blocked h j k q := by
  apply Classical.byContradiction
  intro no
  rcases o1 with ⟨hih, hhq, hql⟩
  rcases o2 with ⟨hhj, hjk, hkq⟩
  simp only [Balanced,Blocked,amount] at b1 b2 bp p no
  -- Classify the four parent cuts first. Balance and the blocking condition
  -- discard most combinations before the two child cuts are examined.
  rcases hi with ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩ | ⟨loi,hii,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hj hk hl hh hq; omega) | skip
  all_goals rcases hj with ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩ | ⟨loj,hij,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hk hl hh hq; omega) | skip
  all_goals rcases hk with ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩ | ⟨lok,hik,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hl hh hq; omega) | skip
  all_goals rcases hl with ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩ | ⟨lol,hil,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hh hq; omega) | skip
  all_goals rcases hh with ⟨loh,hih,ea,eb,ec⟩ | ⟨loh,hih,ea,eb,ec⟩ | ⟨loh,hih,ea,eb,ec⟩ | ⟨loh,hih,ea,eb,ec⟩ | ⟨loh,hih,ea,eb,ec⟩ | ⟨loh,hih,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no hq; omega) | skip
  all_goals rcases hq with ⟨loq,hiq,ea,eb,ec⟩ | ⟨loq,hiq,ea,eb,ec⟩ | ⟨loq,hiq,ea,eb,ec⟩ | ⟨loq,hiq,ea,eb,ec⟩ | ⟨loq,hiq,ea,eb,ec⟩ | ⟨loq,hiq,ea,eb,ec⟩
  all_goals simp only [ea,eb,ec] at b1 b2 bp p no
  all_goals clear ea eb ec
  all_goals first | (clear b1 b2 no ; omega) | skip
  all_goals omega

end TreeAdjoiningLanguages.KSObstruction
