import Q484.Height.BernardiSeriesAdd

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K G : Type*} [NormedField K] [CharZero K] [AddCommGroup G]

theorem bernardi_odd_coeff {P : PowerSeries K} (even : sigmaEven P)
    (n : ℕ) (hn : Even n) : coeff n (bernardiSeries P) = 0 := by
  obtain ⟨g,hg,eg,_⟩ := bernardi_series_factor even
  rw [hg]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul]
    apply eg
    obtain ⟨k,hk⟩ := hn
    exact ⟨k-1,by omega⟩

/-- Oddness on the punctured subgroup uses only the two given
convergent evaluations at opposite arguments. -/
theorem bernardi_odd_value (z : G →+ K) (σ : G → K) (P : PowerSeries K)
    (even : sigmaEven P)
    (values : ∀ A, A ≠ 0 → SeriesValue (z A) (bernardiSeries P) (σ A))
    (A : G) (ha : A ≠ 0) : σ (-A) = -σ A := by
  have hm := values (-A) (neg_ne_zero.mpr ha)
  rw [map_neg] at hm
  have hp := bernardi_rescale_value (values A ha)
  have hn := bernardi_rescale_value hm
  rw [bernardi_rescale_neg _ (bernardi_odd_coeff even)] at hn
  apply hn.1.unique
  exact hp.1.neg.congr_fun (fun n => by simp [neg_mul])

end Q484.Height
