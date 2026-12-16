import Q473Plus.Lie.ChartCheck
import Q473Plus.Lie.IntegralRoot
namespace Q473Plus.Lie.Greenberg
open Polynomial

theorem chart_solution {A ι τ : Type} {S : Type*} [CommRing A] [CommRing S]
    [DecidableEq A] [DecidableEq A[X]] [Fintype ι] [Fintype τ]
    (a : τ → Option ι → Option ι → A) (F : Finset A) (q : A) (D : ChartCode A ι τ)
    (cert : chartTest a F q D = true) (e : A →+* S) (π z : S)
    (root : eval₂ e z D.1 = 0) (s : ℕ) (hq : e q ∣ π^s)
    (deep : ∀ b ∈ F, π^(12*s) ∣ e b) :
    ∃ y : ι → S, ∀ t, π^(12*s) ∣ form (a t) e (π^s) y := by
  obtain ⟨δ,hδ⟩ := hq
  let φ := eval₂RingHom e z
  have comp : φ.comp C = e := by
    ext b
    simp [φ]
  have eq : φ (C q) = e q := by simp [φ]
  refine ⟨fun i => δ * φ (D.2.1 i),fun t => ?_⟩
  have val := ((chartTest_iff _ _ _ _).mp cert).2.2 t
  have err : π^(12*s) ∣ φ (form (a t) C (C q) D.2.1) :=
    specialize_error F D.1 e z π root _ deep _ _ val
  rw [form_map,comp,eq] at err
  rw [hδ,mul_comm (e q),form_scale]
  exact dvd_mul_of_dvd_right err _

end Q473Plus.Lie.Greenberg

