import Q484.Smooth.GlobalIdealPhase
import Q484.Smooth.PhaseBound

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

theorem letterIdealMask {α β σ K G : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    {d N : ℕ} [NeZero N] (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (ζ : K) (hζ : ζ ^ N = 1) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (f : α × β → JetIndex d J × G) {B : ℝ}
    (hE : ∀ c j, ‖E c j‖ ≤ 1) (hB : 0 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (i j : RetainedBox full m L) :
    let T := L + full.card * (m-1)
    ‖globalJetIdeal τ full m L J E ζ M q l f i j‖ ≤
      (T:ℝ) * (1 + Fintype.card σ * (Fintype.card ↥(allSelections α (β × Fin d)) *
        (1 + d * (B * (N + (N:ℝ) * J))) ^ Fintype.card (α × β))) ^ T := by
  intro T
  let z := fun r => simplexNode (M r) (q r (f r).2) (f r).1
  let y := fun r => q r (f r).2
  let b := (d:ℝ) * (B * (N + (N:ℝ) * J))
  have hb : 0 ≤ b := by unfold b; positivity
  have hz (r : α × β) (p : Fin d) : ‖z r p‖ ≤ b :=
    simplexNode_bound _ _ _ (hM r) p
  have hu : ‖τ ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne N)).mp
    rw [← norm_pow, ← map_pow, hζ, map_one, norm_one, one_pow]
  have h1 : ‖Complex.exp (globalSymbol τ v ζ l z y).1‖ ≤ 1 := by
    rw [globalSymbol_exp τ v ζ hζ, map_pow, norm_pow, hu, one_pow]
  have h2 (p : σ) : ‖globalDirection τ v z p‖ ≤
      Fintype.card ↥(allSelections α (β × Fin d)) * (1+b)^Fintype.card (α × β) := by
    rw [globalDirection_word, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _c : ↥(allSelections α (β × Fin d)), (1+b)^Fintype.card (α × β) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hv, multiJetWord_prod, norm_prod]
        refine (mul_le_of_le_one_right (by positivity) (hE c p)).trans ?_
        calc
          _ ≤ ∏ _r : α × β, (1+b) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
            intro r _
            cases pattern c r with
            | none => simpa using (le_add_of_nonneg_right hb : (1:ℝ) ≤ 1+b)
            | some a => simpa using (hz r a).trans (le_add_of_nonneg_left zero_le_one)
          _ = _ := by simp
      _ = _ := by simp
  rw [globalJetIdeal_phase τ full m L J v E hv ζ M q l f (globalSymbol τ v ζ l z y)
    (globalSymbol_exp τ v ζ hζ l z y).symm rfl]
  have h := phaseAction_bound full m L (globalSymbol τ v ζ l z y) h1 h2 i j
  rw [max_eq_right (by positivity)] at h
  simpa only [one_mul, T, b] using h

end Q484.PositiveSection
