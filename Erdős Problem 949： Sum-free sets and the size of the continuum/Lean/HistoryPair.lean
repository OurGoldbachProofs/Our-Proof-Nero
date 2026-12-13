import HistoryGraph

namespace E949.History

variable {ι : Type*}

def OnSide (side : ι → Option Bool) (x : ι → ℚ) (b : Bool) : Prop :=
  ∀ i, x i ≠ 0 → together (side i) (some b)

/-- A mixed-centre P obstruction with two old endpoints always descends
    along a single branch. This covers a centre supported on the root. -/
theorem pair_descend {side : ι → Option Bool} {p w z : ι → ℚ}
    (ps : ∃ b, OnSide side p b) (ws : ∃ b, OnSide side w b)
    (zs : ∃ b, OnSide side z b) (eq : w+z=p+p) :
    ∃ b, OnSide side p b ∧ OnSide side w b ∧ OnSide side z b := by
  obtain ⟨b,hp⟩ := ps
  obtain ⟨c,hw⟩ := ws
  obtain ⟨d,hz⟩ := zs
  have co : ∀ i, w i + z i = p i + p i := fun i => congrFun eq i
  by_cases same : c = d
  · subst d
    refine ⟨c, ?_, hw, hz⟩
    intro i hi
    by_contra h
    have a : w i = 0 := by by_contra hn; exact h (hw i hn)
    have e : z i = 0 := by by_contra hn; exact h (hz i hn)
    exact hi (by linarith [co i])
  · refine ⟨b,hp,?_,?_⟩
    · intro i hi
      by_contra h
      have pi0 : p i = 0 := by by_contra hn; exact h (hp i hn)
      have zi : z i ≠ 0 := fun he => hi (by linarith [co i])
      have a := hw i hi
      have e := hz i zi
      unfold together at a e h
      grind
    · intro i hi
      by_contra h
      have pi0 : p i = 0 := by by_contra hn; exact h (hp i hn)
      have wi : w i ≠ 0 := fun he => hi (by linarith [co i])
      have a := hw i wi
      have e := hz i hi
      unfold together at a e h
      grind

/-- If both endpoints were new, their signs would either force the
    forbidden centre into the spectrum or make its marked entry zero. -/
theorem pair_two_new {p w z t : ι → ℚ} {j : ι}
    (nw : w = t ∨ w = -t) (nz : z = t ∨ z = -t)
    (eq : w+z=p+p) (pj : p j ≠ 0) (neg : p ≠ w) : False := by
  have cases' : z = w ∨ z = -w := by
    rcases nw with rfl|rfl <;> rcases nz with rfl|rfl <;> simp
  rcases cases' with h|h
  · apply neg
    funext i
    rw [h] at eq
    have e : w i + w i = p i + p i := congrFun eq i
    linarith
  · apply pj
    rw [h] at eq
    have e : w j + -w j = p j + p j := congrFun eq j
    linarith

/-- Once a new endpoint occurs, the centre and the other endpoint must
    be carried by opposite branches, and the marked entry lies in the root. -/
theorem pair_separate {side : ι → Option Bool} {p w z : ι → ℚ}
    {j : ι} {b c : Bool} (ps : OnSide side p b) (zs : OnSide side z c)
    (cross : ∀ s, ∃ i, side i = some s ∧ w i ≠ 0)
    (eq : w+z=p+p) (pj : p j ≠ 0) (zj : z j = p j) :
    b ≠ c ∧ side j = none ∧
    (∀ i, side i = some b → w i = 2*p i) ∧
    (∀ i, side i = some c → w i = -z i) := by
  have co : ∀ i, w i + z i = p i + p i := fun i => congrFun eq i
  have diff : b ≠ c := by
    intro hbc
    subst c
    obtain ⟨i,h,hw⟩ := cross (!b)
    have bad : ¬ together (side i) (some b) := by
      rw [h]
      cases b <;> simp [together]
    have pi0 : p i = 0 := by by_contra hn; exact bad (ps i hn)
    have zi0 : z i = 0 := by by_contra hn; exact bad (zs i hn)
    exact hw (by linarith [co i])
  refine ⟨diff,?_,?_,?_⟩
  · have a := ps j pj
    have d := zs j (by rwa [zj])
    unfold together at a d
    grind
  · intro i hi
    have zi0 : z i = 0 := by
      by_contra hn
      have d := zs i hn
      unfold together at d
      grind
    linarith [co i]
  · intro i hi
    have pi0 : p i = 0 := by
      by_contra hn
      have d := ps i hn
      unfold together at d
      grind
    linarith [co i]

/-- For a mixed fork the root coefficient is doubled, whereas a split
    coefficient only occurs once in each copy. -/
theorem pair_fork {amp scale baseJ baseA : ℚ}
    (bj : baseJ ≠ 0) (ba : baseA ≠ 0) (nz : scale ≠ 0)
    (root : 2 * amp * baseJ = scale * baseJ)
    (split : amp * baseA = 2 * scale * baseA) : False := by
  have hj : 2 * amp = scale := mul_right_cancel₀ bj root
  have ha : amp = 2 * scale := mul_right_cancel₀ ba split
  exact nz (by linarith)

#print axioms pair_descend
#print axioms pair_two_new
#print axioms pair_separate
#print axioms pair_fork
end E949.History

