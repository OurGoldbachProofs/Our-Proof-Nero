import Q484.AddGauss.Operator
import Q484.AddGauss.Series

open Q484.Local Q484.AddGauss
namespace Q484.Mixed
noncomputable section

/-- Apply the divided operators in the order 0, 1, ..., d-1. -/
def orderedDeriv {A : Type} : {d : ℕ} → (Fin d → ℕ → A → A) → (Fin d → ℕ) → A → A
  | 0, _, _, f => f
  | _ + 1, D, n, f => orderedDeriv (fun i => D i.succ) (fun i => n i.succ) (D 0 (n 0) f)

/-- The relation can be pointwise equality restricted to the bounded chart. -/
theorem orderedDeriv_compare {A B : Type} (P : A → B → Prop) {d : ℕ}
    (D : Fin d → ℕ → A → A) (E : Fin d → ℕ → B → B)
    (step : ∀ i k f g, P f g → P (D i k f) (E i k g))
    (n : Fin d → ℕ) {f : A} {g : B} (h : P f g) :
    P (orderedDeriv D n f) (orderedDeriv E n g) := by
  induction d generalizing f g with
  | zero => exact h
  | succ d ih =>
    exact ih (fun i => D i.succ) (fun i => E i.succ) (fun i => step i.succ)
      (fun i => n i.succ) (step 0 (n 0) f g h)

theorem divided_compare {A B : Type} (P : A → B → Prop)
    (D : A → A) (E : B → B)
    (step : ∀ f g, P f g → P (D f) (E g))
    (U : ℕ → A → A) (V : ℕ → B → B)
    (scale : ∀ k f g, P f g → P (U k f) (V k g))
    (n : ℕ) {f : A} {g : B} (h : P f g) :
    P (U n (D^[n] f)) (V n (E^[n] g)) := by
  apply scale
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step _ _ ih

/-- Only equality on the bounded locus is needed at each step. Both
normalizations live over their own scalar fields. -/
theorem ordered_divided_compare {A B K L G : Type} [CommRing A] [CommRing B]
    [Field K] [Field L] [Algebra L A] [Algebra K B] {d : ℕ}
    (S : G → Prop) (ev : G → A → L) (val : G → B → L)
    (D : Fin d → A →+ A) (E : Fin d → B →+ B)
    (step : ∀ i f g, (∀ y, S y → ev y f = val y g) →
      ∀ y, S y → ev y (D i f) = val y (E i g))
    (scale : ∀ (k : ℕ) f g y, S y → ev y f = val y g →
      ev y (algebraMap L A (k.factorial : L)⁻¹ * f) =
      val y (algebraMap K B (k.factorial : K)⁻¹ * g))
    (n : Fin d → ℕ) {f : A} {g : B} (h : ∀ y, S y → ev y f = val y g) :
    ∀ y, S y →
      ev y (orderedDeriv (fun i k a => algebraMap L A (k.factorial : L)⁻¹ * (D i)^[k] a) n f) =
      val y (orderedDeriv (fun i k b => algebraMap K B (k.factorial : K)⁻¹ * (E i)^[k] b) n g) := by
  let P := fun a b => ∀ y, S y → ev y a = val y b
  refine orderedDeriv_compare P
    (fun i k a => algebraMap L A (k.factorial : L)⁻¹ * (D i)^[k] a)
    (fun i k b => algebraMap K B (k.factorial : K)⁻¹ * (E i)^[k] b) ?_ n h
  intro i k a b hab
  exact divided_compare P (D i) (E i) (step i)
    (fun m a => algebraMap L A (m.factorial : L)⁻¹ * a)
    (fun m b => algebraMap K B (m.factorial : K)⁻¹ * b)
    (fun m a b he y hy => scale m a b y hy (he y hy)) k hab

variable {K R G σ : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [CommRing R] [Algebra K R] [AddCommGroup G]
  {X : σ → R} {w : σ → ℝ} {δ : ℝ}

set_option maxHeartbeats 1000000 in
theorem explicit_multi (hδ : 0 < δ) (S : G → Prop) (ev : G → R → K)
    (bound : ∀ y, S y → ∀ f s, ChartBound (K := K) X w f s → ‖ev y f‖ ≤ s)
    {d : ℕ} (a : Fin d → K → G) (D : Fin d → ℕ → R → R)
    (op : ∀ i n f s, ChartBound (K := K) X w f s →
      ChartBound (K := K) X w (D i n f) (s * (δ⁻¹)^n))
    (axis : ∀ i y, S y → ∀ z : K, ‖z‖ < δ →
      S (y + a i z) ∧ ∀ f, ev (y + a i z) f = ∑' n, ev y (D i n f) * z ^ n)
    (y : G) (hy : S y) (f : R) (s : ℝ) (hf : ChartBound (K := K) X w f s) :
    (∀ n, ‖ev y (orderedDeriv D n f)‖ * δ ^ (∑ i, n i) ≤ s) ∧
      ∀ z : Fin d → K, ‖z‖ < δ → S (y + ∑ i, a i (z i)) ∧
        ev (y + ∑ i, a i (z i)) f = ∑' n, ev y (orderedDeriv D n f) * ∏ i, z i ^ n i := by
  induction d generalizing f s with
  | zero =>
    refine ⟨fun n => ?_, fun z _ => ?_⟩
    · simpa [orderedDeriv] using bound y hy f s hf
    · simp [hy, orderedDeriv]
  | succ d ih =>
    have run := fun k : ℕ =>
      ih (fun i => a i.succ) (fun i => D i.succ)
        (fun i => op i.succ) (fun i => axis i.succ)
        (D 0 k f) _ (op 0 k f s hf)
    let b := fun k : ℕ => fun n : Fin d → ℕ => ev y (orderedDeriv (fun i => D i.succ) n (D 0 k f))
    have hb := fun k => (run k).1
    have eb := fun k => (run k).2
    let c := fun n : Fin (d+1) → ℕ => b (n 0) (fun i => n i.succ)
    have hc (n : Fin (d+1) → ℕ) : ‖c n‖ * δ ^ (∑ i, n i) ≤ s := by
      rw [Fin.sum_univ_succ, add_comm, pow_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hb (n 0) (fun i => n i.succ))
        (pow_nonneg hδ.le (n 0))).trans_eq (by rw [mul_assoc, inv_pow, inv_mul_cancel₀
          (pow_ne_zero _ hδ.ne'), mul_one])
    refine ⟨hc, fun z hz => ?_⟩
    let t : Fin d → K := fun i => z i.succ
    have ht : ‖t‖ < δ := (pi_norm_lt_iff hδ).mpr fun i =>
      (norm_le_pi_norm z i.succ).trans_lt hz
    have he := axis 0 _ (eb 0 t ht).1 (z 0) ((norm_le_pi_norm z 0).trans_lt hz)
    rw [Fin.sum_univ_succ, add_comm (a 0 _), ← add_assoc]
    refine ⟨he.1, (he.2 f).trans ?_⟩
    change _ = ∑' n, c n * ∏ i, z i ^ n i
    rw [tsum_fin_cons _ (summable_norm_series c hδ hc z hz).of_norm]
    apply tsum_congr
    intro k
    rw [(eb k t ht).2, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [Fin.prod_univ_succ]
    simp [c, b, t, mul_assoc, mul_left_comm, mul_comm]

end
end Q484.Mixed
