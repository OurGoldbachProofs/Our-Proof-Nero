import Q484.QuantFull.Stopped

namespace Q484.QuantTheta
open Q484.Main Q484.Quant Filter
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K]
    {r u : ℕ} {E : ℝ} {z : ι → K}

theorem stoppedModuli {seq : QuantitativeInput r u E z} {A C : ℝ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p c : ℕ} {stage q M : ℕ → ℕ}
    (hA : 0 < A) (hc : 0 < c) (h : Stopped seq A C τ U v p stage q M) :
    let P := fun n => primeWindowSet ⌊seq.powerStage A n (stage n)⌋₊
    let N := fun n => M n ^ (Fintype.card ι * r)
    ∀ᶠ n in atTop, 0 < N n ∧ ∀ l : ↥(P n), l.val ∣ N n ∧ c.Coprime l.val := by
  intro P N
  have large : ∀ᶠ n in atTop, ∀ i ∈ Finset.range u, (c:ℝ) ≤ seq.powerStage A n i :=
    (eventually_all_finset _).mpr fun i hi =>
      (seq.powerStage_tendsto hA (Finset.mem_range.mp hi)).eventually (eventually_ge_atTop _)
  unfold Stopped at h
  filter_upwards [h,large] with n hn hl
  obtain ⟨hj,hm,_,_,_,_,hs,_⟩ := hn
  obtain ⟨_,_,_,_,_,hN,_,hd,_⟩ := hs
  have hlarge : c ≤ ⌊seq.powerStage A n (stage n)⌋₊ :=
    Nat.le_floor (hl _ (Finset.mem_range.mpr hj))
  unfold N
  rw [hm]
  refine ⟨hN,fun l => ⟨hd l,?_⟩⟩
  have hlt : c < l.val := hlarge.trans_lt (primeWindow_mem l.property).1
  exact ((primeWindow_mem l.property).2.2.coprime_iff_not_dvd.mpr
    (fun hdiv => hlt.not_ge (Nat.le_of_dvd hc hdiv))).symm

#print axioms stoppedModuli
end Q484.QuantTheta
