import Q484.CrystalFull.ManyLeftStable
import Q484.CrystalFull.ManyApprox
import Q484.CrystalFull.ManyCurves

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial Filter Topology
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

structure ReductionWindow (P : Nat.Primes → Prop) (h : ℕ)
    (W : Submodule ℂ (Words σ h → ℂ)) (tests : Finset (Fin 5 → ℤ)) where
  J : Type
  D : Type
  v : J → Words σ h → ℤ
  a : D → Words σ h → ℤ
  gen : W = Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ)))
  eqs : ∀ y, y ∈ W ↔ ∀ t, ∑ i, (a t i : ℂ) * y i = 0
  S : Finset ℕ
  prime : ∀ r ∈ S, Nat.Prime r
  good : ∀ r, ∀ hr : r ∈ S, P ⟨r,prime r hr⟩
  stable : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J),
    leftTate d ⟨r,prime r hr⟩ g (fun i => (v j i : ZMod r)) ∈
      Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r)))
  small : ∀ s, ∀ z ∈ tests, ∀ t j,
    |∑ i, a t i * (∑ l, leftInteger s z i l * v j l)| < (2 : ℤ) ^ S.card

/-- A single finite list of integral tests works for all the samples, and
a single error multiplier suffices for a given sample at every stage. -/
theorem many_stage_bound (h : ℕ) :
    ∃ tests : Finset (Fin 5 → ℤ), ∀ (F : Frame ℂ) (U B : σ → Frame ℂ),
      F.det ≠ 0 → (∀ i, F.det = (U i).det) → (∀ i, (B i).det = 1) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Submodule ℂ (Words σ h → ℂ),
        ReductionWindow d (GoodPlace d) h W tests →
        ∀ v ∈ W, ∃ w ∈ W,
          ‖pairColumn h F (fun i => F * B i) - w‖ ≤ C * ‖pairColumn h F U - v‖ := by
  obtain ⟨tests,ht⟩ := many_left_tests σ h
  refine ⟨tests,?_⟩
  intro F U B hf he hb
  obtain ⟨T,htarget,hs⟩ := simultaneous_transport h F U B hf he hb
  refine ⟨‖T‖,norm_nonneg _,?_⟩
  intro W M v hv
  refine ⟨T v, hs W (ht W ?_) v hv, ?_⟩
  · intro s z hz
    exact left_stable d M.v M.a W M.gen M.eqs M.S M.prime M.good M.stable s z (M.small s z hz)
  · rw [← htarget,← map_sub]
    exact T.le_opNorm _

theorem many_sample_limit (h : ℕ) :
    ∃ tests : Finset (Fin 5 → ℤ), ∀ (F : Frame ℂ) (U B : σ → Frame ℂ),
      F.det ≠ 0 → (∀ i, F.det = (U i).det) → (∀ i, (B i).det = 1) →
      ∀ W : ℕ → Submodule ℂ (Words σ h → ℂ),
        (∀ᶠ n in atTop, Nonempty (ReductionWindow d (GoodPlace d) h (W n) tests)) →
        ∀ v : ℕ → Words σ h → ℂ, (∀ᶠ n in atTop, v n ∈ W n) →
        Tendsto v atTop (𝓝 (pairColumn h F U)) →
        ∃ w : ℕ → Words σ h → ℂ, (∀ᶠ n in atTop, w n ∈ W n) ∧
          Tendsto w atTop (𝓝 (pairColumn h F (fun i => F * B i))) := by
  obtain ⟨tests,ht⟩ := simultaneous_approximation (σ := σ) h
  refine ⟨tests,?_⟩
  intro F U B hf he hb W hw
  apply ht F U B hf he hb W
  filter_upwards [hw] with n hn
  obtain ⟨M⟩ := hn
  intro s z hz
  exact left_stable d M.v M.a _ M.gen M.eqs M.S M.prime M.good M.stable s z (M.small s z hz)

end
end Q484.CrystalFull
