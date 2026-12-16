import Mathlib

namespace Q484.Smooth

/- Lines 810–815. Specialize R to the ring of integers and K to its
   fraction field. The clearing assertion quantifies over the entire
   ideal, including sums of products of distinct denominators. -/
variable {R K α β : Type*} [CommRing R] [CommRing K] [Algebra R K]

def IdealClears (D : Ideal R) (x : K) : Prop :=
  ∀ a ∈ D, ∃ b : R, algebraMap R K a * x = algebraMap R K b

variable {D E : Ideal R} {x y : K}

theorem IdealClears.restrict (hx : IdealClears D x) (h : E ≤ D) :
    IdealClears E x :=
  fun a ha => hx a (h ha)

theorem IdealClears.mul (hx : IdealClears D x) (hy : IdealClears E y) :
    IdealClears (D * E) (x * y) := by
  intro a ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro r hr s hs
    obtain ⟨b, hb⟩ := hx r hr
    obtain ⟨c, hc⟩ := hy s hs
    refine ⟨b * c, ?_⟩
    rw [map_mul, map_mul, ← hb, ← hc]
    ac_rfl
  · intro r s hr hs
    obtain ⟨b, hb⟩ := hr
    obtain ⟨c, hc⟩ := hs
    exact ⟨b + c, by rw [map_add, add_mul, hb, hc, map_add]⟩

theorem IdealClears.sum {s : Finset α} {f : α → K}
    (hf : ∀ i ∈ s, IdealClears D (f i)) :
    IdealClears D (∑ i ∈ s, f i) := by
  intro a ha
  classical
  have h : ∀ i ∈ s, ∃ b : R, algebraMap R K a * f i = algebraMap R K b :=
    fun i hi => hf i hi a ha
  choose! b hb using h
  exact ⟨∑ i ∈ s, b i, by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl hb⟩

theorem idealClearsFinProduct {n : ℕ} (f : Fin n → K)
    (hf : ∀ i, IdealClears D (f i)) :
    IdealClears (D ^ n) (∏ i, f i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact fun a _ => ⟨a, mul_one _⟩
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem idealClearsPaths (den : α → Ideal R) (s : Finset α) (paths : Finset β)
    (length : β → ℕ) (x : (p : β) → Fin (length p) → K) (L : ℕ)
    (hlen : ∀ p ∈ paths, length p ≤ L)
    (hf : ∀ p ∈ paths, ∀ t, ∃ a ∈ s, IdealClears (den a) (x p t)) :
    IdealClears ((∏ a ∈ s, den a) ^ L) (∑ p ∈ paths, ∏ t, x p t) := by
  classical
  refine IdealClears.sum fun p hp => ?_
  have h : ∀ t, IdealClears (∏ a ∈ s, den a) (x p t) := by
    intro t
    obtain ⟨a, ha, hx⟩ := hf p hp t
    apply hx.restrict
    rw [← Finset.mul_prod_erase s den ha]
    exact Ideal.mul_le_left
  exact (idealClearsFinProduct (x p) h).restrict (Ideal.pow_le_pow_right (hlen p hp))

end Q484.Smooth
