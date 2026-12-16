import Q484.Spectral.GroupedExclusion
import Q484.Spectral.GeometricCost

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical

def sharedBit (l r b : Fin 2) : ℂ := if l = b ∧ r = b then 1 else 0
def sharedData (d : ℕ) (l r : Fin d) : ℂ := if r = l then 1 else 0

/- At each endpoint the coordinates are exactly the t words and data
   labels. Each station has the t coordinates of its own bit. -/
def identityEdgeProduct {s d t : ℕ}
    (B : Fin t → Fin s → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (D : Fin t → Fin d → Fin d → ℂ) : SiteTensor s d t :=
  fun x => ∏ k, (∏ i, B k i ((x (.inl 0) k).1 i) ((x (.inl 1) k).1 i)
    (x (.inr i) k)) * D k (x (.inl 0) k).2 (x (.inl 1) k).2

theorem identityEdgeDecomposition (s d t : ℕ) :
    grouped s d t (identityPower s d t) =
      identityEdgeProduct (s := s) (t := t) (fun _ _ => sharedBit) (fun _ => sharedData d) := by
  funext x
  by_cases h : grouped s d t (identityPower s d t) x = 1
  · rw [h]
    have he := (grouped_identity s d t x).mp h
    symm
    apply Finset.prod_eq_one
    intro k _
    obtain ⟨hl,hr,hd⟩ := he k
    simp [sharedBit, sharedData, hl, hr, hd]
  · have hz : grouped s d t (identityPower s d t) x = 0 := by
      unfold grouped identityPower at h ⊢
      split <;> simp_all
    rw [hz]
    rw [grouped_identity] at h
    obtain ⟨k,hk⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hd : (x (.inl 1) k).2 = (x (.inl 0) k).2
    · have hn : ¬ ∀ i, (x (.inl 0) k).1 i = x (.inr i) k ∧
          (x (.inl 1) k).1 i = x (.inr i) k :=
        fun he => hk ⟨funext fun i => (he i).1, funext fun i => (he i).2, hd⟩
      obtain ⟨i,hi⟩ := not_forall.mp hn
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [sharedBit, hi]
    · simp [sharedData, hd]

theorem identityPlaneLower {s d t : ℕ} {Ω : Type*}
    (φ : Ω → SiteTensor s d t → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (mult : ∀ B D, φ ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k))
    (cost : Fin s → ℝ) (v : ℝ)
    (hb : ∀ k i, bit k i sharedBit = exp (cost i * log 2 / a))
    (hd : ∀ k, data k (sharedData d) = exp (v * log 2 / a))
    (bounded : BddAbove (Set.range fun w =>
      a * (log (φ w (grouped s d t (identityPower s d t))) / log 2))) :
    (t : ℝ) * ((∑ i, cost i) + v) ≤ planeValue φ a (identityPower s d t) := by
  refine le_trans ?_ (le_ciSup bounded ω)
  rw [identityEdgeDecomposition, mult]
  simp only [hb, hd, ← Real.exp_sum, ← Real.exp_add, Real.log_exp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.sum_mul]
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  apply le_of_eq
  field_simp

theorem identityPlaneSaving {s d t : ℕ} {Ω : Type*}
    (φ : Ω → SiteTensor s d t → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (mult : ∀ B D, φ ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k))
    (η γ v : ℝ) (x : ℕ → ℝ) (cost : ℕ → ℝ)
    (hb : ∀ k (i : Fin s), bit k i sharedBit = exp (idealStation η (x (i.val+1)) * log 2 / a))
    (hd : ∀ k, data k (sharedData d) = exp (v * log 2 / a))
    (bounded : BddAbove (Set.range fun w =>
      a * (log (φ w (grouped s d t (identityPower s d t))) / log 2)))
    (hcost : ∑ i ∈ Finset.range (s+1), cost i ≤
      (∑ i ∈ Finset.range s, idealStation η (x (i+1))) + v - γ / 2) :
    (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤
      planeValue φ a (identityPower s d t) := by
  refine le_trans ?_ (identityPlaneLower φ ω a ha bit data mult
    (fun i => idealStation η (x (i.val+1))) v hb hd bounded)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Fin.sum_univ_eq_sum_range cost (s+1),
    ← Fin.sum_univ_eq_sum_range (fun i => idealStation η (x (i+1))) s] at hcost
  exact le_sub_iff_add_le.mp hcost

end
end Q484.Spectral
