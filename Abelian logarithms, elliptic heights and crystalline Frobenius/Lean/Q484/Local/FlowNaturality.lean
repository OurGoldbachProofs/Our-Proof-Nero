import Q484.Local.ChartHom
import Q484.Local.SeparateSections

namespace Q484.Local

variable {K R S : Type*} [NormedField K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S]
  (φ : R →ₐ[K] S) (D : R →+ R) (E : S →+ S)
  (comm : ∀ f, φ (D f) = E (φ f))

/-- Pointwise agreement of the two differentiated pullbacks suffices. -/
theorem flowIntertwineOfPoints [IsAlgClosed K] [IsReduced S] [Algebra.FiniteType K S]
    (h : ∀ (ev : S →ₐ[K] K) f, ev (φ (D f)) = ev (E (φ f))) :
    ∀ f, φ (D f) = E (φ f) :=
  fun f => separateSections (K := K) (fun ev => h ev f)

include comm

theorem flowIterateNatural (f : R) (n : ℕ) :
    φ (D^[n] f) = E^[n] (φ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', comm, ih, Function.iterate_succ_apply' E]

theorem flowSeriesNatural (a : R →ₐ[K] K) (b : S →ₐ[K] K)
    (hab : ∀ f, a f = b (φ f)) (z : K) (f : R) :
    (∑' n : ℕ, a (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) =
      ∑' n : ℕ, b (E^[n] (φ f)) * (n.factorial : K)⁻¹ * z ^ n := by
  apply tsum_congr
  intro n
  rw [hab, flowIterateNatural φ D E comm]

/-- This version accepts the characters supplied by generatedChartFlow,
independently of how convergence on each chart was proved. -/
theorem flowPointsNatural (a a' : R →ₐ[K] K) (b b' : S →ₐ[K] K)
    (hab : ∀ f, a f = b (φ f)) (z : K)
    (ha : ∀ f, a' f = ∑' n : ℕ, a (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n)
    (hb : ∀ g, b' g = ∑' n : ℕ, b (E^[n] g) * (n.factorial : K)⁻¹ * z ^ n) :
    a' = b'.comp φ := by
  apply AlgHom.ext
  intro f
  rw [AlgHom.comp_apply, ha, hb, flowSeriesNatural φ D E comm a b hab]

theorem flowHomNatural [CharZero K] [CompleteSpace K]
    (dc : ∀ a : K, D (algebraMap K R a) = 0)
    (dl : ∀ f g, D (f*g) = D f * g + f * D g)
    (ec : ∀ a : K, E (algebraMap K S a) = 0)
    (el : ∀ f g, E (f*g) = E f * g + f * E g)
    (b : S →ₐ[K] K) (z : K)
    (hs : ∀ g, Summable (fun n : ℕ => ‖b (E^[n] g) * (n.factorial : K)⁻¹ * z ^ n‖)) :
    ∃ hr : ∀ f, Summable (fun n : ℕ =>
        ‖(b.comp φ) (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n‖),
      chartHom D dc dl (b.comp φ) z hr = (chartHom E ec el b z hs).comp φ := by
  have hr (f : R) : Summable (fun n : ℕ =>
      ‖(b.comp φ) (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n‖) := by
    simp only [AlgHom.comp_apply, flowIterateNatural φ D E comm]
    exact hs (φ f)
  exact ⟨hr, flowPointsNatural φ D E comm (b.comp φ) _ b _ (fun _ => rfl) z
    (fun _ => rfl) (fun _ => rfl)⟩

end Q484.Local
