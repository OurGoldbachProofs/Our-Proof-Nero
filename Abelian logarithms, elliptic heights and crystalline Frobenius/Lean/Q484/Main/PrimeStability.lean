import Q484.Main.ShearTests
import Q484.Scales.PrimeSet
import Q484.Stopping.ShearStability

namespace Q484.Main
open Q484.Scales Q484.Stopping Q484.Readout Filter Finset
open scoped Classical

def primeWindowSet (y : ℕ) := (Ioc y (2*y)).filter Nat.Prime

theorem primeWindow_mem {y p : ℕ} (hp : p ∈ primeWindowSet y) :
    y < p ∧ p ≤ 2*y ∧ p.Prime := by
  simpa only [primeWindowSet, mem_filter, mem_Ioc, and_assoc] using hp

instance primeWindowFact {y : ℕ} (p : ↥(primeWindowSet y)) : Fact p.val.Prime :=
  ⟨(primeWindow_mem p.property).2.2⟩

theorem primeWindow_supply {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) :
    ∀ᶠ r in atTop,
      let y := window b r (j r)
      Real.log 2 / 20 * y / Real.log y ≤ (primeWindowSet y).card ∧
        16 * Q484.Scales.count b r (j r) ≤ (primeWindowSet y).card := by
  let P := fun r => primeWindowSet (window b r (j r))
  have h := eventually_prime_set hb hj (show (0:ℝ) < 1 by norm_num) P
    (Eventually.of_forall fun r => by
      refine ⟨fun p hp => ⟨(primeWindow_mem hp).1.le,(primeWindow_mem hp).2.1⟩,
        fun p hp => (primeWindow_mem hp).2.2, ?_⟩
      rw [one_mul]
      exact le_rfl)
  have ht : Tendsto (fun r => window b r (j r)) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    exact along_stages hj (P := fun r i => n ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))
  filter_upwards [h, ht.eventually eventually_prime_density] with r h1 h2
  exact ⟨by rw [mul_div_assoc]; exact h2, h1.1⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prime_stable (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    {b d : ℕ} (hd : d = Fintype.card (Fin k → Letter ι))
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (TensorWord ι k → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((TensorWord ι k → ZMod p.val) ≃ₗ[ZMod p.val] (TensorWord ι k → ZMod p.val))),
      (∀ w : ι → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r), ∃ g : G r,
        ∀ z : TensorWord ι k → ZMod p.val,
          ρ r p g z = ((intTensorShear k w).map (Int.castRingHom (ZMod p.val))).mulVec z) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-a)) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : ι → ℂ,
        tensorShear k x z ∈ equationSpace ℂ (F r) := by
  intro F P W B _ h ρ hρ upper
  let C := fun r => ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p
  let E := fun r => complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r))
  let s := fun r => (univ : Finset (G r))
  let u := fun r => (univ : Finset (C r))
  let D := fun r => (degree b r (j r) : ℝ)
  have hD : Tendsto D atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj)
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hu := moving_ceil_upper s u E D hD (A := A) (show (0:ℝ) < 1 by norm_num) ha'
    (Eventually.of_forall (fun _ => univ_nonempty)) (by
      filter_upwards [upper] with r hr
      exact ⟨univ_nonempty, fun z _ => hr z⟩)
  refine eventual_equation_shear k atTop F s u
    (fun r => successThreshold 1 a (D r) (u r).card) E
    (fun r => movesAt (W r) (ρ r)) ?_ hu
  intro w
  have hc : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc1 : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  filter_upwards [eventual_shear_tests k τ U v hd hj hb hc hc1 ha w,
    primeWindow_supply hb hj, hρ w] with r ht hp hact
  intro hm
  have htest := ht (G r) (P r) (fun p hmem => (primeWindow_mem hmem).2.1)
    hp.1 hp.2 (B r) (h r) (ρ r) hact hm
  simpa only [s,u,E,D,C,card_univ] using htest

end Q484.Main

