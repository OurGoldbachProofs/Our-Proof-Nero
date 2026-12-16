import Q484.HeightGrid.MarkConstant
import Q484.Division.IntegralNorm
import Q484.PositiveSection.LetterMask
import Q484.HeightGrid.HJet

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open MvPolynomial NumberField
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {I H F L X Y : Type} [Field F] [NumberField F] [NormedField L]
  [IsUltrametricDist L] [Nonempty (MarkParam I H)]

section
variable {J K : Type} [NormedField K] [Nonempty (MarkParam I J)]
theorem cm_constant_integral (c : I → F) (a : F)
    {base N factor cut deg jet u v k : ℕ} (hk : k ≤ jet) (hu : u ≤ deg+jet) (hv : v ≤ deg+jet)
    (hint : ∃ z : 𝓞 F, ((base^u*k.factorial*N^v : ℕ) : F) * a = algebraMap (𝓞 F) F z) :
    (MarkSeries.constant (J := J) a).layerIntegral c base N factor cut deg jet := by
  intro h _ b hb
  have hh : h = 0 := by
    by_contra hn
    simp [MarkSeries.constant, hn] at hb
  subst h
  refine ⟨[], k, u, v, by simp, by simp, hk, by simpa using hu,
    by simpa using hv, ?_⟩
  obtain ⟨z,hz⟩ := hint
  refine ⟨C z, ?_⟩
  simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.factorial_zero, mul_one,
    MarkSeries.term, MarkSeries.constant, Finset.univ_eq_empty, Finset.prod_empty,
    map_C, ← map_mul, hz]

theorem cm_constant_expansion (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (σ : F →+* K) (hφ : ∀ x, φ (C x) = σ x)
    (M : Matrix X Y F) {base N factor cut deg jet u v k : ℕ} {B : ℝ}
    (hk : k ≤ jet) (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hB : 0 ≤ B)
    (hint : ∀ i j, ∃ z : 𝓞 F, ((base^u*k.factorial*N^v : ℕ) : F) * M i j = algebraMap (𝓞 F) F z)
    (hnorm : ∀ i j, ‖σ (M i j)‖ ≤ B) :
    MatrixExpansion c φ R base N factor cut deg jet B (M.map σ) := by
  refine ⟨Unit, fun i j => MarkSeries.constant (M i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine (hasSum_ite_eq (0 : ℕ) ((M.map σ) i j)).congr_fun ?_
    intro h
    by_cases hh : h = 0 <;> simp [MarkSeries.constant_layer, hh, hφ]
  · intro i j h
    rw [MarkSeries.constant_layer]
    by_cases hh : h = 0
    · simpa [hh, hφ] using hnorm i j
    · rw [if_neg hh, map_zero, norm_zero]
      positivity
  · intro i j h b hb
    have hh : h = 0 := by
      by_contra hn
      simp [MarkSeries.constant, hn] at hb
    subst h
    simpa [MarkSeries.constant, hφ] using hnorm i j
  · intro i j h _ b _
    simp [MarkSeries.constant]
  · exact fun i j => cm_constant_integral c (M i j) hk hu hv (hint i j)

end

theorem cm_constant_den (c : I → F) (φ : MvPolynomial (MarkParam I H) F →+* L)
    (R : MarkParam I H → ℝ) (τ : F →+* L) (hφ : ∀ x, φ (C x) = τ x)
    (M : Matrix X Y F) {base N factor cut deg jet u v k D : ℕ} {B : ℝ}
    (hk : k ≤ jet) (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hB : 0 ≤ B)
    (dvd : D ∣ base^u * k.factorial * N^v)
    (hint : ∀ i j, IdealClears (Ideal.span {(D : 𝓞 F)}) (M i j))
    (loss : 1 ≤ ‖(D : L)‖ * B) :
    MatrixExpansion c φ R base N factor cut deg jet B (M.map τ) := by
  refine cm_constant_expansion c φ R τ hφ M hk hu hv hB ?_ ?_
  · intro i j
    have mem : ((base^u * k.factorial * N^v : ℕ) : 𝓞 F) ∈ Ideal.span {(D : 𝓞 F)} :=
      Ideal.mem_span_singleton.mpr (Nat.cast_dvd_cast dvd)
    simpa only [map_natCast] using hint i j _ mem
  · intro i j
    obtain ⟨z,hz⟩ := hint i j _ (Ideal.subset_span (Set.mem_singleton (D : 𝓞 F)))
    have h := Q484.Division.integral_norm_le_one τ z
    rw [← hz, map_mul, map_natCast, map_natCast, norm_mul] at h
    have hp : 0 < ‖(D : L)‖ := by
      by_contra! hn
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn hB)) (zero_lt_one.trans_le loss)
    exact le_of_mul_le_mul_left (h.trans loss) hp

theorem cm_jet_loss (p : ℕ) [hp : Fact p.Prime] (L : Type) [NormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] (n T : ℕ) {B : ℝ}
    (hn : ‖(n : L)‖ = 1) (hb : (p : ℝ) ^ T ≤ B) :
    1 ≤ ‖((n * T.factorial : ℕ) : L)‖ * B := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [Nat.cast_mul, norm_mul, hn, one_mul]
  calc
    1 = ((p : ℝ)⁻¹)^T * (p : ℝ)^T := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')]
    _ ≤ _ := mul_le_mul (hJet_factorial p L T) hb (by positivity) (norm_nonneg _)

variable {α β σ G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] 
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (w : ↥(allSelections α (β × Fin d)) → σ → F)
    (χ : α × β → G → G →* Fˣ) (ζ : F) (Q : α × β → G → Fin d → ZMod N)

theorem cm_mark_jet (l : Ξ) (mask : Finset (Fin k)) (he : letter l = Sum.inr mask)
    (den : ℕ) (hw : ∀ i j, (den : F) * w i j ∈ (integralClosure ℤ F).toSubring)
    (hζ : ζ ^ N = 1)
    (c : I → F) (φ : MvPolynomial (MarkParam I H) F →+* L)
    (R : MarkParam I H → ℝ) (τ : F →+* L) (hφ : ∀ x, φ (C x) = τ x)
    {base factor cut deg jet u v : ℕ} {B : ℝ}
    (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hB : 0 ≤ B) :
    let T := J + full.card * (m-1)
    let D := Fintype.card (α × β → G) * den ^ T * T.factorial
    T ≤ jet → Fintype.card (α × β → G) * den ^ T ∣ base^u * N^v →
    1 ≤ ‖(D : L)‖ * B →
    MatrixExpansion c φ R base N factor cut deg jet B
      ((letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l).map τ) := by
  intro T D hk hd loss
  rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask he]
  refine cm_constant_den c φ R τ hφ _ hk hu hv hB ?_ ?_ loss
  · rw [mul_right_comm (base ^ u)]
    exact mul_dvd_mul hd (dvd_refl T.factorial)
  let v' := fun i j => (s l : F) * w i j
  have hw' (i j) : (den : F) * v' i j ∈ (integralClosure ℤ F).toSubring := by
    change (den : F) * ((s l : F) * w i j) ∈ _
    rw [mul_left_comm]
    exact (integralClosure ℤ F).toSubring.mul_mem
      (show (s l : F) ∈ integralClosure ℤ F from by
        simpa using (integralClosure ℤ F).algebraMap_mem (s l)) (hw i j)
  have hz : (ζ ^ s l) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (s l), zpow_mul, zpow_natCast, hζ, one_zpow]
  let μ := fun (x : Subtype P₀) (_ : RetainedBox full m J) (g : α × β → G) =>
    (ζ ^ s l) ^ (globalResidue x.val (fun r => Q r (g r))).val
  have hμ (x : Subtype P₀) (a g) : ∃ n : ℕ, n ≠ 0 ∧ μ x a g ^ n = 1 := by
    refine ⟨N, NeZero.ne N, ?_⟩
    dsimp only [μ]
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  apply globalBlocks_den (Subtype P₀)
  intro x i j
  exact jetLetterDen full m J J₀ v' (multiJetWord pattern) (multiCharacter χ)
    (μ x) (hμ x) den hw' i j

end Q484.Signed
