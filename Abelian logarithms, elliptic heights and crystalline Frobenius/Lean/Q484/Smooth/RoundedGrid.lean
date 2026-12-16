import Q484.Smooth.GridFrobenius
import Q484.Smooth.CoordBounds
import Q484.Smooth.CorrectionRound
import Q484.Smooth.EntryRound
import Q484.Smooth.GridValueBound
import Q484.Smooth.GridScaleBound
import Q484.Smooth.GridCard

namespace Q484.Smooth
open Q484.Compression
open scoped NumberField

set_option maxHeartbeats 1300000 in
theorem rounded_grid {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (N s m H : ℕ) (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (D : Fin (m*s) × Bool → Matrix I I ℂ)
    (A C : Fin (m*s) × Bool → Matrix I I K)
    {δ ε : ℝ} {U M P : ℕ} (hRL : R * L = 1)
    (hl : ∀ j k, ‖L j k‖ ≤ 2^M) (hr : ∀ j k, ‖R j k‖ ≤ 2^M)
    (ha : ∀ t j k, ‖D t j k - σ (A t j k)‖ ≤ δ)
    (hc : ∀ t j k, ‖σ (C t j k) -
      (L * Matrix.diagonal (gridValue N s m H x t) * R - D t) j k‖ ≤ ε)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : δ+ε ≤ 1 / 2^P)
    (hb : 2 / (2 : ℝ)^bits ≤ δ+ε)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖slice (fun t => (A t).map σ + (C t).map σ) word
        (out.map σ) (input.map σ) a - exactTest N s m H a‖^2) ≤ 1 / (2 : ℝ)^(U^400) := by
  have hd' : Fintype.card I ≤ 2^U :=
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : δ+ε ≤ 1 := he.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by norm_num))
  obtain ⟨h1,h2,h3⟩ := grid_scale_bound ((gridCard L R hRL).trans hd')
    (by positivity : (0:ℝ) ≤ 2^M) (le_refl _) (by positivity : (0:ℝ) ≤ 2^M)
    (le_refl _) (add_nonneg hδ hε) hs
  obtain ⟨out,ho⟩ := gaussianDyadicEntryRound σ ii hii bits
    (coordOut (gridEmbed N s m H) * R) (fun j k => by rw [coordOut_mul_apply]; exact hr _ _) hb h3
  obtain ⟨input,hi⟩ := gaussianDyadicEntryRound σ ii hii bits
    (L * coordIn (gridEmbed N s m H)) (fun j k => by rw [mul_coordIn_apply]; exact hl _ _) hb h2
  refine ⟨out,input,fun j k => (ho j k).1,fun j k => (hi j k).1,
    fun τ j k => (ho j k).2.2 τ,fun τ j k => (hi j k).2.2 τ,?_⟩
  refine grid_frobenius N s m H x L R _ _ _ hRL ?_ (fun j k => (ho j k).2.1)
    (fun j k => (hi j k).2.1) hd' hn (by positivity) (le_refl _) he
    (gridSliceBudget s L R hRL hd) hu hm hp hx hx'
  intro t j k
  exact corrected_entryApprox_diag_round L _ R (D t) ((A t).map σ) ((C t).map σ)
    hl (gridValue_bound N s m H (tail_scale hu hx hx').1 t) zero_le_one hr
    (ha t) hδ (hc t) hε h1 j k

end Q484.Smooth

