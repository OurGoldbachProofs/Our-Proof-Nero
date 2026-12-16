import Q484.Upper.NodeTowerHeight
namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem nodeVaryHeight {m D : ℕ → ℕ} (scale : PaperScale m D) (k₁ d k : ℕ)
    (e : ℕ)
    (c : ℝ) (hc : ((2*(k₁+65):ℕ):ℝ) ≤ c) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let β := Fin ⌈X (m i)^3⌉₊
    let J₀ := m i * ⌈R⌉₊^(k₁+65)
    let N := m i ^ k
    let b₁ := (m i:ℝ)^e
    ∀ (direction : (Fin k₁ → Fin d) → ℂ), (∀ g, ‖direction g‖ ≤ b₁) →
    ∀ (J n : ℕ) (δ : ℝ) (M₀ : Fin k₁ → Matrix (Fin d) (Fin d) ℂ),
      (J:ℝ) ≤ m i * R^c → (n:ℝ) ≤ 2^((m i:ℝ)*R^c) → δ ≤ 1 →
      (∀ t j l, ‖M₀ t j l‖ ≤ b₁) →
      1 + d * (b₁ * (N + (N:ℝ)*J₀)) ≤ Real.exp (R^c) ∧
      ((N:ℝ)*J₀)^Fintype.card (Fin k₁) ≤ (2:ℝ)^(R^(10*c)) ∧
      (∀ g, ‖globalFullTransform M₀ direction g‖ + δ ≤ (2:ℝ)^(R^c)) ∧
      (n:ℝ) * (Real.exp (J₀ * R^c) ^ Fintype.card (Fin k₁ × β) *
        globalProperEntryBound (Fin k₁) β d (m i) J b₁) ≤ (2:ℝ)^((m i:ℝ)*R^(10*c)) ∧
      (n:ℝ) * (globalProperEntryBound (Fin k₁) β d (m i) J b₁ *
        simplexLoss d J₀ b₁ ^ Fintype.card (Fin k₁ × β)) ≤ (2:ℝ)^((m i:ℝ)*R^(10*c)) ∧
      0 ≤ cornerEntryBound (Fin k₁) β (Fin d) (m i) J ((N:ℝ)*J₀) (2^(R^c)) ∧
      cornerEntryBound (Fin k₁) β (Fin d) (m i) J ((N:ℝ)*J₀) (2^(R^c)) ≤
        (2:ℝ)^((m i:ℝ)*R^(10*c)) := by
  have hc2 : 2 ≤ c := by push_cast at hc; linarith [Nat.cast_nonneg (α := ℝ) k₁]
  filter_upwards [nodeTowerHeight scale k₁ d k e (fun _ => 0) c hc,
    coset_power_scale scale (e*k₁+e+1) 0 0 c (by linarith),
    scale.m_top.eventually (eventually_ge_atTop (Fintype.card (Fin k₁ → Fin d)+1))]
    with i height htp hm
  intro R β J₀ N b₁ direction hdir J n δ M₀ hJ hn hδ hM
  obtain ⟨hr,hP,_,hv,ha,hb,ub⟩ := height J n δ M₀ hJ hn hδ hM
  refine ⟨hr,hP,?_,hv,ha,hb,ub⟩
  intro g
  have hm' : (Fintype.card (Fin k₁ → Fin d):ℝ)+1 ≤ (m i:ℝ) := by exact_mod_cast hm
  have h1 : 1 ≤ b₁ := one_le_pow₀ (show (1:ℝ) ≤ m i by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin k₁ → Fin d))])
  have h2 : 1 ≤ b₁^k₁ * b₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h1
  have htp' := (htp (fun _ => 0) (fun _ => by simp)).2
  rw [Nat.cast_pow, pow_succ, pow_add, pow_mul] at htp'
  have hnorm : ‖globalFullTransform M₀ direction g‖ ≤
      (Fintype.card (Fin k₁ → Fin d):ℝ) * (b₁^k₁ * b₁) := by
    unfold globalFullTransform
    refine (norm_sum_le _ _).trans ?_
    have hcst := Finset.sum_const (s := (Finset.univ : Finset (Fin k₁ → Fin d))) (b₁^k₁ * b₁)
    rw [Finset.card_univ, nsmul_eq_mul] at hcst
    rw [← hcst]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul ?_ (hdir x) (norm_nonneg _) (by positivity)
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun t _ => norm_nonneg (M₀ t (x t) (g t))) (fun t _ => hM t (x t) (g t)))
  refine le_trans ?_ htp'
  change ‖globalFullTransform M₀ direction g‖ + δ ≤ b₁^k₁ * b₁ * (m i:ℝ)
  refine (add_le_add hnorm (hδ.trans h2)).trans ?_
  rw [mul_comm (b₁^k₁ * b₁) (m i:ℝ)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hm' (zero_le_one.trans h2)

end Q484.Upper