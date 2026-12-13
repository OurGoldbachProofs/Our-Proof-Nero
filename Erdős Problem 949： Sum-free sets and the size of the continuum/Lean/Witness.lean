import Geometry
namespace E949
variable {ι : Type} {U S : Set (ι → ℚ)} {p x y : ι → ℚ} {a b : ℚ}

theorem witness (hx : Mix p U x a) (hy : Mix p U y b) (hab : b ≤ a)
    (hu : U.Nonempty) (hp : ∀ v ∈ U, p + v ∈ S)
    (free : ∀ v ∈ S, ∀ w ∈ S, v + w ∉ S)
    (neg : p ∉ S) (hd : x - y ∈ S)
    (low : Set ι) (hz : ∀ i ∉ low, ∀ u ∈ U, u i = 0)
    (closed : ∀ v ∈ S, ∀ w ∈ S, (∀ i ∉ low, v i = p i) →
      (∀ i ∉ low, w i = p i) → mid v w ∈ S) :
    0 < a - b ∧ a - b < 1 ∧
    (∀ i ∉ low, (x-y) i = (a-b)*p i) ∧
    (∀ i, ((x-y) i = 0 ∧ ∀ u ∈ U, (p+u) i = 0) ↔
      (p i = 0 ∧ ∀ u ∈ U, u i = 0)) := by
  have outside : ∀ i, (∀ u ∈ U, u i = 0) → (x-y) i = (a-b)*p i := by
    intro i hi
    rw [Pi.sub_apply, hx.outside i hi, hy.outside i hi, sub_mul]
  have bounds : 0 < a-b ∧ a-b < 1 := by
    refine strict_mass (T := {v | v ∈ S ∧ ∀ i ∉ low, v i = p i}) hx hy hab hu
      ?_ ?_ (fun _ h => h.1) free neg hd ?_
    · intro u h
      exact ⟨hp u h, fun i hi => by rw [Pi.add_apply, hz i hi u h, add_zero]⟩
    · intro v hv w hw
      refine ⟨closed v hv.1 w hw.1 hv.2 hw.2, ?_⟩
      intro i hi
      simp only [mid, hv.2 i hi, hw.2 i hi]
      ring
    · intro h
      exact ⟨hd, fun i hi => by rw [outside i (hz i hi), h, one_mul]⟩
  refine ⟨bounds.1,bounds.2,fun i hi => outside i (hz i hi), ?_⟩
  intro i
  constructor
  · rintro ⟨hd0,h0⟩
    have val : ∀ {v c}, Mix p U v c → v i = (2*c-1)*p i := by
      intro v c hv
      induction hv with
      | point => ring
      | offset h =>
        have he := h0 _ h
        rw [Pi.add_apply] at he
        linarith
      | pair _ _ ih ik => simp only [mid, ih, ik]; ring
    have eq : (a-b)*p i = 0 := by
      rw [Pi.sub_apply, val hx, val hy] at hd0
      linarith
    have hi := (mul_eq_zero.mp eq).resolve_left (ne_of_gt bounds.1)
    exact ⟨hi,fun u h => by simpa [hi] using h0 u h⟩
  · rintro ⟨hi,h⟩
    exact ⟨by rw [outside i h, hi, mul_zero],fun u hu => by simp [hi,h u hu]⟩

#print axioms witness
end E949

