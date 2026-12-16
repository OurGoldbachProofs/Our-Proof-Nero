import Q484.Crystal.TraceTransportRelatedMap
import Q484.Crystal.TraceTransportEndpointCompare
import Q484.Crystal.TraceTransportReduction

namespace Q484.Crystal
open Filter
universe u
variable {R S : Type u} {K : Type*} [CommRing R] [CommRing S] [NormedField K]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    [IsAdicComplete (Ideal.span {(p:R)}) R] [IsAdicComplete (Ideal.span {(p:S)}) S]
set_option maxHeartbeats 7000000
local notation "J" => Ideal.span {(p:S)}

theorem trace_transport_endpoint_family
    (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (φ : R →+* R) (h : TraceFrobRelated p r A (A.map φ))
    (hu : ¬ IsUnit (p:R)) (hv : ¬ IsUnit (p:S))
    (g : ℕ → R →+* S) (g₀ : R →+* S)
    (step : ∀ n, (g n).comp φ = g (n+1)) (fix : g₀.comp φ = g₀)
    (ι : S →+* K) (hι : ∀ x, ‖ι x‖ ≤ 1)
    (m : ℕ → ℕ) (pos : ∀ᶠ n in atTop, 0 < m n)
    (close : ∀ᶠ n in atTop, ∀ x, g₀ x - g n x ∈ J^(m n)) :
    ∃ (E : ℕ → Matrix (Fin 2) (Fin 2) K) (N : ℕ),
      (∀ n ≥ N, ∃ l : TraceFrobRelated p (r*n) (A.map (g 0)) (A.map g₀),
        E n = (l.matrix hv).map ι) ∧
      (∀ n ≥ N, E (n+1) = ((h.matrix hu).map g₀).map ι * E n) ∧
      ∀ᶠ n in atTop, ∀ i j, ∃ a : K, ‖a‖ ≤ 1 ∧
        (E n - frobeniusProduct (fun m => ((h.matrix hu).map (g m)).map ι) n) i j =
        ι (p:S)^(m n)*a := by
  let C := fun n => A.map (g n)
  let W := A.map g₀
  have eq : ∀ᶠ n in atTop, W.map (Ideal.Quotient.mk (J^(m n))) =
      (C n).map (Ideal.Quotient.mk (J^(m n))) := by
    filter_upwards [close] with n hn
    exact congrArg (fun b : R →+* S ⧸ J^(m n) => A.map b)
      (show (Ideal.Quotient.mk (J^(m n))).comp g₀ = (Ideal.Quotient.mk (J^(m n))).comp (g n)
        from RingHom.ext fun x => Ideal.Quotient.eq.mpr (hn x))
  obtain ⟨N,near⟩ := eventually_atTop.1 (pos.and eq)
  choose s hs using fun n => h.specialize hu (g n) hv (C (n+1))
    (congrArg (fun b : R →+* S => A.map b) (step n))
  obtain ⟨k,hk⟩ := h.specialize hu g₀ hv W (congrArg (fun b : R →+* S => A.map b) fix)
  obtain ⟨E,e,d,t⟩ := trace_transport_endpoint_compare C W hv s k ι hι N
    (fun n hn => TraceFrobRelated.near (C n) W (near n hn).1 (near n hn).2) m pos eq
  refine ⟨E,N,e,by rw [hk]; exact d,?_⟩
  filter_upwards [t] with n hn
  rw [← trace_transport_product_map ι (fun i => (s i).matrix hv)
    (fun i => ((h.matrix hu).map (g i)).map ι) (fun i => by rw [hs i]) n]
  exact hn

end Q484.Crystal
