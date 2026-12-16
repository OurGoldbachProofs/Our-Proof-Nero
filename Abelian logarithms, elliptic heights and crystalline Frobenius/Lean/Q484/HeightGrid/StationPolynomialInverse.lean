import Q484.HeightGrid.StationInverse
import Q484.HeightGrid.MarkProductIntegral

namespace Q484.HeightGrid
open MvPolynomial NumberField
variable {F V I J K : Type} [Field F] [NumberField F] [NormedField K]

theorem clearsGrid.neg {a : ℕ} {p : MvPolynomial V F} (hp : clearsGrid a p) :
    clearsGrid a (-p) := by
  obtain ⟨z,hz⟩ := hp
  exact ⟨-z, by rw [mul_neg, hz, map_neg]⟩

theorem clearsGrid.pow {a : ℕ} {p : MvPolynomial V F} (hp : clearsGrid a p) (n : ℕ) :
    clearsGrid (a^n) (p^n) := by
  obtain ⟨z,hz⟩ := hp
  exact ⟨z^n, by rw [map_pow, ← hz, mul_pow, Nat.cast_pow, map_pow]⟩

private theorem factorialGrid_mul {base N a b k a' b' k' : ℕ} {p q : MvPolynomial V F}
    (hp : clearsGrid (base^a * k.factorial * N^b) p)
    (hq : clearsGrid (base^a' * k'.factorial * N^b') q) :
    clearsGrid (base^(a+a') * (k+k').factorial * N^(b+b')) (p*q) := by
  apply (hp.mul hq).dvd
  obtain ⟨r,hr⟩ := Nat.factorial_mul_factorial_dvd_factorial_add k k'
  refine ⟨r, ?_⟩
  rw [pow_add, pow_add, hr]
  ac_rfl

variable {L base N u v : ℕ}

theorem xiPower_integral (X₀ : Fin (L+1) → MvPolynomial V F)
    (hx : ∀ j, clearsGrid (base^(j.val+u) * j.val.factorial * N^(j.val+v)) (X₀ j))
    (n k : ℕ) :
    clearsGrid (base^(k+n*u) * k.factorial * N^(k+n*v)) (xiPower X₀ n k) := by
  classical
  unfold xiPower
  apply clearsGrid.sum
  intro w hw
  have hw' := (Finset.mem_filter.mp hw).2
  have prod (s : Finset (Fin n)) :
      clearsGrid (base^((∑ i ∈ s, (w i).val) + s.card*u) *
        (∑ i ∈ s, (w i).val).factorial * N^((∑ i ∈ s, (w i).val) + s.card*v))
        (∏ i ∈ s, X₀ (w i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.succ_mul, Nat.succ_mul]
      rw [show (w i).val + (∑ j ∈ s, (w j).val) + (s.card*u + u) =
          ((w i).val + u) + ((∑ j ∈ s, (w j).val) + s.card*u) by omega,
        show (w i).val + (∑ j ∈ s, (w j).val) + (s.card*v + v) =
          ((w i).val + v) + ((∑ j ∈ s, (w j).val) + s.card*v) by omega]
      exact factorialGrid_mul (hx (w i)) ih
  have h := prod Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.dvd (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow base (Nat.add_le_add_right hw' _))
    (Nat.factorial_dvd_factorial hw')) (pow_dvd_pow N (Nat.add_le_add_right hw' _)))

theorem stationInverse_integral {u' v' : ℕ}
    (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F) (c : I → F)
    (hx : ∀ j, clearsGrid (base^(j.val+u) * j.val.factorial * N^(j.val+v)) (X₀ j))
    (hc : clearsGrid (base^u' * N^v') (C (c i) : MvPolynomial (MarkParam I J) F))
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut k : ℕ) :
    (stationInverse i X₀ k).layerIntegral c base N factor cut 0 k := by
  intro h _ b _
  refine ⟨[], k, k+(h-1)*u+u'*h, k+(h-1)*v+v'*h, by simp, by simp, le_rfl, ?_, ?_, ?_⟩
  · have h₁ := Nat.mul_le_mul_right u (Nat.sub_le h 1)
    have h₂ := Nat.mul_le_mul_left h hu
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm h u'] at h₂
    omega
  · have h₁ := Nat.mul_le_mul_right v (Nat.sub_le h 1)
    have h₂ := Nat.mul_le_mul_left h hv
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm h v'] at h₂
    omega
  · have hprod := (xiPower_integral X₀ hx (h-1) k).neg.mul (hc.pow h)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hprod
    simp only [MarkSeries.term, stationInverse, smallCoordinate, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, List.map_nil, List.prod_nil, List.length_nil,
      Nat.factorial_zero, mul_one]
    rw [pow_add, pow_add N]
    convert hprod using 1 <;> ac_rfl

omit [NumberField F] in
theorem stationInverse_cut_degree
    (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F) (c : I → F)
    (hd : ∀ j, (X₀ j).totalDegree ≤ j.val) (cut k : ℕ) :
    (jetCut ((stationInverse i X₀ k).layer c) cut).totalDegree ≤ k := by
  unfold jetCut
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun h _ => ?_)
  cases h with
  | zero => simp [MarkSeries.layer, markedLayer, stationInverse]
  | succ n =>
    rw [stationInverse_layer, totalDegree_neg]
    refine (totalDegree_mul _ _).trans ?_
    rw [← map_pow, totalDegree_C, zero_add]
    exact xiPower_degree X₀ hd n k

theorem stationPolynomialInverse_exists {u' v' : ℕ}
    (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F) (c : I → F)
    (hd : ∀ j, (X₀ j).totalDegree ≤ j.val)
    (hx : ∀ j, clearsGrid (base^(j.val+u) * j.val.factorial * N^(j.val+v)) (X₀ j))
    (hc : clearsGrid (base^u' * N^v') (C (c i) : MvPolynomial (MarkParam I J) F))
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut k : ℕ) :
    ∃ P : MvPolynomial (MarkParam I J) F,
      P = jetCut ((stationInverse i X₀ k).layer c) cut ∧ P.totalDegree ≤ k ∧
      clearsGrid (jetDenominator base N factor cut 0 k) P ∧
      (stationInverse i X₀ k).integralTerms c base N factor cut 0 k := by
  have h := (stationInverse_integral i X₀ c hx hc hu hv factor cut k).toIntegral
  exact ⟨_, rfl, stationInverse_cut_degree i X₀ c hd cut k, h.clear, h⟩

noncomputable def stationXiLayers (ξ : MarkParam I J) (a : Fin (L+1) → F)
    (j : Fin (L+1)) : MvPolynomial (MarkParam I J) F :=
  C (a j) * X ξ ^ j.val

omit [NumberField F] in
theorem stationXiLayers_degree (ξ : MarkParam I J) (a : Fin (L+1) → F) (j : Fin (L+1)) :
    (stationXiLayers ξ a j).totalDegree ≤ j.val := by
  unfold stationXiLayers
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ?_
  simp

theorem stationXiLayers_clear (ξ : MarkParam I J) (a : Fin (L+1) → F)
    (j : Fin (L+1)) (d : ℕ) (h : ∃ z : 𝓞 F, (d : F) * a j = algebraMap (𝓞 F) F z) :
    clearsGrid d (stationXiLayers ξ a j) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨C z * X ξ ^ j.val, ?_⟩
  rw [stationXiLayers, ← mul_assoc, ← map_mul, hz, map_mul, map_C, map_pow, map_X]

theorem stationXiInverse_exists {u' v' : ℕ}
    (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F) (c : I → F)
    (hx : ∀ j, ∃ z : 𝓞 F,
      ((base^(j.val+u) * j.val.factorial * N^(j.val+v) : ℕ) : F) * a j = algebraMap (𝓞 F) F z)
    (hc : ∃ z : 𝓞 F, ((base^u' * N^v' : ℕ) : F) * c i = algebraMap (𝓞 F) F z)
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut k : ℕ) :
    ∃ P : MvPolynomial (MarkParam I J) F,
      P = jetCut ((stationInverse i (stationXiLayers ξ a) k).layer c) cut ∧ P.totalDegree ≤ k ∧
      clearsGrid (jetDenominator base N factor cut 0 k) P ∧
      (stationInverse i (stationXiLayers ξ a) k).integralTerms c base N factor cut 0 k := by
  refine stationPolynomialInverse_exists i _ c (stationXiLayers_degree ξ a)
    (fun j => stationXiLayers_clear ξ a j _ (hx j)) ?_ hu hv factor cut k
  obtain ⟨z,hz⟩ := hc
  exact ⟨C z, by rw [← map_mul, hz, map_C]⟩


omit [NumberField F] in
theorem stationXiInverse_error (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (ultra : ∀ y z : K, ‖y + z‖ ≤ max ‖y‖ ‖z‖)
    {M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : ‖x ξ‖ ≤ r) (ha : ∀ j, ‖σ (a j)‖ ≤ M) (k : ℕ)
    (hc : σ (c i) ≠ 0) (hmul : ‖σ (c i)‖ * M ≤ 1)
    {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hmp : m ≤ P)
    (small : ‖σ (c i)‖ ≤ (2:ℝ)^m * (2:ℝ)^(-gain))
    (radius : ‖σ (c i) * (∑ j, σ (a j) * x ξ ^ j.val)‖ ≤ (2:ℝ)^(-gain)) :
    ‖((∑ j, σ (a j) * x ξ ^ j.val) - (σ (c i))⁻¹)⁻¹ -
      eval x (MvPolynomial.map σ
        (jetCut ((stationInverse i (stationXiLayers ξ a) k).layer c) (seriesCutOrder gain P)))‖ ≤
        max ((2:ℝ)^(-40 * P)) (‖σ (c i)‖ * r^(k+1)) := by
  let φ := (eval x).comp (MvPolynomial.map σ)
  have he (j : Fin (L+1)) : φ (stationXiLayers ξ a j) = σ (a j) * x ξ ^ j.val := by
    simp [φ, stationXiLayers]
  have hec : φ (C (c i)) = σ (c i) := by simp [φ]
  have hb (j : Fin (L+1)) : ‖φ (stationXiLayers ξ a j)‖ ≤ M * r^j.val := by
    rw [he, norm_mul, norm_pow]
    exact mul_le_mul (ha j) (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) hm
  have h := stationInverse_error i (stationXiLayers ξ a) c φ ultra hm hr hr' hb k
    (by rwa [hec]) (by rwa [hec]) hg hp hmp (by rwa [hec]) (by simpa only [hec, map_sum, he] using radius)
  simp only [hec, map_sum, he] at h
  simpa only [φ, RingHom.comp_apply] using h


end Q484.HeightGrid
