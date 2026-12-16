import Q484.Local.RowMaximum

namespace Q484.Local
open NumberField MvPolynomial

variable {F V S D : Type} [Field F] [NumberField F] [Fintype S] [Fintype D]
  {t : ℕ} (raw : S → Matrix (Fin t × D) (Fin t × D) (MvPolynomial V F))

abbrev waveIndex := Σ i : Fin t, Σ u : S, Σ k : D, Σ r : D,
  ↥(raw u (i,k) (i,r)).support

noncomputable def waveSamples (i : Fin t) (j : waveIndex raw) : F :=
  (raw j.2.1 (i,j.2.2.1) (i,j.2.2.2.1)).coeff j.2.2.2.2.val

noncomputable def waveMf := rowMf (waveSamples raw)
noncomputable def waveMa := rowMa (waveSamples raw)
noncomputable def waveCost (i : Fin t) (v : F → ℝ) : ℝ :=
  Real.log (rowMaximum (fun _ : Fin 1 => waveSamples raw i) v)

noncomputable def waveF (i : Fin t) (l : FinitePlace F) := waveCost raw i l
noncomputable def waveA (i : Fin t) (l : InfinitePlace F) := waveCost raw i l

theorem wave_log (v : F → ℝ) (hv : ∀ x, 0 ≤ v x) :
    Real.log (rowMaximum (waveSamples raw) v) ≤ ∑ i, waveCost raw i v := by
  apply rowMaximum_log
  · intro i
    exact Real.log_nonneg (rowMaximum_one _ _)
  intro i j
  have h := rowMaximum_one (fun _ : Fin 1 => waveSamples raw i) v
  by_cases hp : 0 < v (waveSamples raw i j)
  · exact Real.log_le_log hp (rowMaximum_le (fun _ : Fin 1 => waveSamples raw i) v 0 j)
  · rw [le_antisymm (not_lt.mp hp) (hv _), Real.log_zero]
    exact Real.log_nonneg h

theorem wave_full (v : F → ℝ) (hv : v 0 = 0)
    (u : S) (d : V →₀ ℕ) (i : Fin t) (k r : D) :
    v ((raw u (i,k) (i,r)).coeff d) ≤ rowMaximum (waveSamples raw) v := by
  by_cases h : d ∈ (raw u (i,k) (i,r)).support
  · exact rowMaximum_le (waveSamples raw) v i ⟨i,u,k,r,⟨d,h⟩⟩
  · rw [(not_ne_iff.mp (mt mem_support_iff.mpr h)),hv]
    exact zero_le_one.trans (rowMaximum_one _ _)

theorem wave_full_f (l : FinitePlace F) (u : S) (d : V →₀ ℕ) (i : Fin t) (k r : D) :
    l ((raw u (i,k) (i,r)).coeff d) ≤ waveMf raw l :=
  wave_full raw l (map_zero l) u d i k r

theorem wave_full_a (l : InfinitePlace F) (u : S) (d : V →₀ ℕ) (i : Fin t) (k r : D) :
    ‖l.embedding ((raw u (i,k) (i,r)).coeff d)‖ ≤ waveMa raw l := by
  rw [InfinitePlace.norm_embedding_eq]
  exact wave_full raw l (map_zero l) u d i k r

theorem wave_hf (l : FinitePlace F) :
    Real.log (waveMf raw l) ≤ ∑ i, waveF raw i l :=
  wave_log raw l (NonnegHomClass.apply_nonneg l)

theorem wave_ha (l : InfinitePlace F) :
    Real.log (waveMa raw l) ≤ ∑ i, waveA raw i l :=
  wave_log raw l (NonnegHomClass.apply_nonneg l)

end Q484.Local

