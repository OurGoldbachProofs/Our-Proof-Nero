import Q484.Smooth.FlattenDigits
import Q484.Smooth.WordDen

namespace Q484.Smooth

variable {k m : ℕ}

def boundedLetter (m : ℕ) : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Prop :=
  Sum.elim (fun v => ∀ i, (v i).natAbs ≤ m) (fun _ => True)

theorem digitLetters_bounded (d : Fin k → ℤ)
    (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m)
    (l : (Fin k → ℤ) ⊕ Finset (Fin k)) (hl : l ∈ digitLetters m d) :
    boundedLetter m l := by
  obtain ⟨w,hw,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
  unfold mixedLetters blockFlatten at hl
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hl
  have hb : ∀ i, (subsetShift (digitFactor m (d j) j) s i).natAbs ≤ m := by
    intro i
    by_cases hi : i ∈ s
    · simpa [subsetShift,hi] using hd j i
    · simp [subsetShift,hi]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hb
  · exact True.intro
  · intro i
    simpa using hb i

variable {R K α I : Type*} [CommRing R] [Field K] [Algebra R K]
    [Fintype I] [DecidableEq I] {J : Ideal R} {L : ℕ}

theorem wordLocal (Z : α → Matrix I I K) (v : List α) (hv : v.length ≤ L)
    (hz : ∀ t ∈ v, ∀ i j, IdealClears J (Z t i j))
    {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ t ∈ v, ∀ (τ : K →+* ℂ) i j, ‖τ (Z t i j)‖ ≤ B) :
    (∀ i j, IdealClears (J ^ L) ((v.map Z).prod i j)) ∧
    ∀ (τ : K →+* ℂ) i j, ‖τ ((v.map Z).prod i j)‖ ≤ ((Fintype.card I : ℝ) * B + 1)^L := by
  classical
  let W := fun t => if t ∈ v then Z t else 0
  have eq : v.map Z = v.map W := List.map_congr_left (fun t ht => by simp [W,ht])
  rw [eq]
  constructor
  · refine wordDen W ?_ v hv
    intro t i j
    by_cases ht : t ∈ v
    · simpa only [W, if_pos ht] using hz t ht i j
    · simp only [W, if_neg ht, Matrix.zero_apply]
      exact fun _ _ => ⟨0, by simp⟩
  · intro τ
    refine wordSize W τ hb ?_ v hv
    intro t i j
    by_cases ht : t ∈ v
    · simpa only [W, if_pos ht] using hs t ht τ i j
    · simpa [W,ht] using hb

end Q484.Smooth
