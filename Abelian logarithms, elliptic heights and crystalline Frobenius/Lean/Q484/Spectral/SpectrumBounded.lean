import Q484.Spectral.PlaneSaving

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {S : Type*} [Fintype S] {d : S → Type*} [∀ i, Fintype (d i)]

/-- Put the entire coefficient on the distinguished site. This works at
zero coefficients as well, so every tensor uses the same block index. -/
def coordinateEmbedding (a : S) (x : ∀ i, d i) (c : ℂ) (i : S) :
    Matrix (d i) Unit ℂ :=
  fun b _ => if b = x i then (if i = a then c else 1) else 0

theorem coordinate_expansion (a : S) (T : (∀ i, d i) → ℂ) :
    (∑ x : ∀ i, d i, contractSites (coordinateEmbedding a x (T x))
      (fun _ => 1)) = T := by
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp [contractSites, coordinateEmbedding]
  · intro x _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm h)
    unfold contractSites
    apply Finset.sum_eq_zero
    intro z _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordinateEmbedding, hi]), zero_mul]
  · simp

theorem spectrum_card_bound (a : S) (T : (∀ i, d i) → ℂ)
    (φ : ((∀ i, d i) → ℂ) → ℝ)
    (ψ : ((∀ i, (∀ j, d j) × d i) → ℂ) → ℝ)
    (u : ((S → Unit) → ℂ) → ℝ)
    (mono : ∀ (A : ∀ i, Matrix (d i) ((∀ j, d j) × d i) ℂ) V,
      φ (contractSites A V) ≤ ψ V)
    (add : ∀ V, ψ (blockTensor V) = ∑ j, φ (V j))
    (embed : ∀ (A : ∀ i, Matrix (d i) Unit ℂ) V, φ (contractSites A V) ≤ u V)
    (unit : u (fun _ => 1) = 1) :
    φ T ≤ Fintype.card (∀ i, d i) := by
  have h := spectral_sum_le (fun x => contractSites (coordinateEmbedding a x (T x))
    (fun _ => 1)) φ ψ mono add
  rw [coordinate_expansion] at h
  refine h.trans ?_
  simpa [unit] using Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => embed (coordinateEmbedding a x (T x)) (fun _ => 1))

theorem spectrumBounded {Ω : Type*} (site : S) (T : (∀ i, d i) → ℂ) (hn : T ≠ 0)
    (φ : Ω → ((∀ i, d i) → ℂ) → ℝ)
    (ψ : Ω → ((∀ i, (∀ j, d j) × d i) → ℂ) → ℝ)
    (u : Ω → ((S → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (d i) ((∀ j, d j) × d i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (embed : ∀ ω (A : ∀ i, Matrix (d i) Unit ℂ) V,
      φ ω (contractSites A V) ≤ u ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (d i) ℂ) V,
      u ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → u ω (fun _ => c) = 1)
    (a : ℝ) (ha : 0 < a) :
    BddAbove (Set.range fun w => a * (log (φ w T) / log 2)) := by
  refine ⟨a * (log (Fintype.card (∀ i, d i)) / log 2), ?_⟩
  rintro _ ⟨w,rfl⟩
  have hp := ordinary_one_le T hn (φ w) (u w) (restrict w) (unit w)
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact Real.log_le_log (zero_lt_one.trans_le hp) (spectrum_card_bound site
    T (φ w) (ψ w) (u w) (mono w) (add w) (embed w) (unit w 1 one_ne_zero))

theorem groupedIdentityNonzero {s d t : ℕ} (hd : 0 < d) :
    grouped s d t (identityPower s d t) ≠ 0 := by
  let x : (i : ChainSites s) → siteBasis s d t i := fun i => match i with
    | .inl _ => fun _ => (fun _ => 0, ⟨0, hd⟩)
    | .inr _ => fun _ => 0
  have hx := (grouped_identity s d t x).mpr (fun _ => ⟨rfl, rfl, rfl⟩)
  intro h
  rw [h] at hx
  exact zero_ne_one hx

end
end Q484.Spectral
