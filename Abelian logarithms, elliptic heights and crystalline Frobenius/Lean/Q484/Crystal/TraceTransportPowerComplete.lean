import Mathlib

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_power_mem_map_iff {R σ : Type*} [CommRing R]
    (I : Ideal R) (hI : I.FG) (n : ℕ) (f : MvPowerSeries σ R) :
    f ∈ (I.map (C : R →+* MvPowerSeries σ R)) ^ n ↔ ∀ m, coeff m f ∈ I ^ n := by
  rw [← Ideal.map_pow]
  exact MvPowerSeries.mem_map_C_iff_of_fg (Ideal.FG.pow hI)

theorem trace_transport_power_mem_iff {R σ : Type*} [CommRing R]
    (a : R) (n : ℕ) (f : MvPowerSeries σ R) :
    f ∈ (Ideal.span {(C a : MvPowerSeries σ R)}) ^ n ↔
      ∀ m, coeff m f ∈ (Ideal.span {a}) ^ n := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    trace_transport_power_mem_map_iff (Ideal.span {a}) (Submodule.fg_span_singleton a) n f

theorem trace_transport_power_dvd_iff {R σ : Type*} [CommRing R]
    (p n : ℕ) (f : MvPowerSeries σ R) :
    ((p : MvPowerSeries σ R) ^ n ∣ f) ↔ ∀ m, (p : R) ^ n ∣ coeff m f := by
  simpa only [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    trace_transport_power_mem_iff (p : R) n f

theorem trace_transport_power_complete_ideal {R : Type*} [CommRing R]
    (σ : Type*) (I : Ideal R) (hI : I.FG) [IsAdicComplete I R] :
    IsAdicComplete (I.map (C : R →+* MvPowerSeries σ R)) (MvPowerSeries σ R) where
  haus' f h := by
    apply MvPowerSeries.ext
    intro i
    rw [map_zero]
    apply IsHausdorff.haus' (I := I)
    intro n
    have hf : f ∈ (I.map (C : R →+* MvPowerSeries σ R)) ^ n := by
      simpa [SModEq.sub_mem] using h n
    simpa [SModEq.sub_mem] using (trace_transport_power_mem_map_iff I hI n f).mp hf i
  prec' f h := by
    have lim (i : σ →₀ ℕ) : ∃ x : R, ∀ n : ℕ, coeff i (f n) - x ∈ I ^ n := by
      obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) (fun n => coeff i (f n)) (by
        intro m n hmn
        have hf : f m - f n ∈ (I.map (C : R →+* MvPowerSeries σ R)) ^ m := by
          simpa [SModEq.sub_mem] using h hmn
        simpa [SModEq.sub_mem] using (trace_transport_power_mem_map_iff I hI m _).mp hf i)
      exact ⟨x, fun n => by simpa [SModEq.sub_mem] using hx n⟩
    choose x hx using lim
    let L : MvPowerSeries σ R := fun i => x i
    refine ⟨L, ?_⟩
    intro n
    suffices f n - L ∈ (I.map (C : R →+* MvPowerSeries σ R)) ^ n by
      simpa [SModEq.sub_mem] using this
    apply (trace_transport_power_mem_map_iff I hI n _).mpr
    intro i
    rw [map_sub]
    exact hx i n

theorem trace_transport_power_complete_C {R : Type*} [CommRing R]
    (σ : Type*) (a : R) [IsAdicComplete (Ideal.span {a}) R] :
    IsAdicComplete (Ideal.span {(C a : MvPowerSeries σ R)}) (MvPowerSeries σ R) := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    trace_transport_power_complete_ideal σ (Ideal.span {a}) (Submodule.fg_span_singleton a)

theorem trace_transport_power_complete (R σ : Type*) [CommRing R] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : R)}) R] :
    IsAdicComplete (Ideal.span {(p : MvPowerSeries σ R)}) (MvPowerSeries σ R) := by
  simpa only [map_natCast] using trace_transport_power_complete_C σ (p : R)

end Q484.Crystal
