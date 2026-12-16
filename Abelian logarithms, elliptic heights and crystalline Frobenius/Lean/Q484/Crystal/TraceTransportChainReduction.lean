import Q484.Crystal.TraceTransportChain
import Q484.Crystal.TraceTransportReduction

namespace Q484.Crystal
open Filter
universe u
variable {R K : Type*} [CommRing R] [NormedField K]

/-- Comparison on the actual reduction at level n, with independently chosen
cohomology modules at the intermediate Frobenius twists. -/
theorem trace_transport_chain_reduction (ι : R →+* K) (hi : ∀ a, ‖ι a‖ ≤ 1)
    (π : R) (m : ℕ → ℕ) (A B : ℕ → Matrix (Fin 2) (Fin 2) R)
    (E F : ℕ → Matrix (Fin 2) (Fin 2) K)
    (hE : ∀ n, (A n).map ι = E n) (hF : ∀ n, (B n).map ι = F n)
    (H : ℕ → ℕ → Type u) [∀ n j, AddCommGroup (H n j)]
    [∀ n j, Module (R ⧸ Ideal.span ({π ^ m n} : Set R)) (H n j)]
    (e : ∀ n j, Fin 2 → H n j)
    (f : ∀ n j, H n (j+1) →ₗ[R ⧸ Ideal.span ({π ^ m n} : Set R)] H n j)
    (g : ∀ n, H n n →ₗ[R ⧸ Ideal.span ({π ^ m n} : Set R)] H n 0)
    (step : ∀ n j i, f n j (e n (j+1) i) =
      ∑ k, Ideal.Quotient.mk (Ideal.span ({π ^ m n} : Set R)) (B j i k) • e n j k)
    (ind : ∀ n, LinearIndependent (R ⧸ Ideal.span ({π ^ m n} : Set R)) (e n 0))
    (act : ∀ᶠ n in atTop, ∀ i, g n (e n n i) =
      ∑ k, Ideal.Quotient.mk (Ideal.span ({π ^ m n} : Set R)) (A n i k) • e n 0 k)
    (comp : ∀ᶠ n in atTop, g n = tracePullChain (f n) n) :
    ∀ᶠ n in atTop, ∀ i j, ∃ a : K, ‖a‖ ≤ 1 ∧
      (E n - frobeniusProduct F n) i j = (ι π) ^ m n * a := by
  apply trace_transport_reduction ι hi π m A B E F hE hF
  filter_upwards [act,comp] with n hn hc
  let ρ := Ideal.Quotient.mk (Ideal.span ({π ^ m n} : Set R))
  rw [trace_transport_product_map ρ B (fun j => (B j).map ρ) (fun _ => rfl) n]
  exact trace_pull_chain_independent (H := H n) (f n) (e n) (fun j => (B j).map ρ)
    (step n) (ind n) n (g n) hc ((A n).map ρ) hn

end Q484.Crystal
