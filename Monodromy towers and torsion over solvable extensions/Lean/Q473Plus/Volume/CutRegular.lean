import Q473Plus.Volume.CutSupport
import Q473Plus.Volume.FreeCone

namespace Q473Plus.Volume
open scoped Classical

theorem coherent_cut_regular {G S : Type} [CommGroup G] [Group.FG G] [CommRing S]
    {r d m : ℕ} (T : Fin r → G) :
    ∃ (J : Type) (_ : Fintype J) (v : Fin r → J → ℤ),
      (∀ w : Fin r → ℕ, IsOfFinOrder (∏ i, T i ^ w i) ↔
        ∀ j, (∑ i, (w i : ℤ) * v i j) = 0) ∧
      ((∀ i k, cutSupport (v i + v k) = cutSupport (v i) + cutSupport (v k)) →
        ∀ (w : Fin r → Fin d → ℕ) (a : Fin d), (∃ i, 0 < w i a) →
          IsOfFinOrder (∏ i, T i ^ w i a) →
          ∀ (z : Fin d → S) (u : Fin r → S) (coefficient : S),
            z a ^ m ∣ (∏ i ∈ Finset.univ.filter (fun i => IsOfFinOrder (T i)),
              Cartier.toricCoordinates w z u i ^ m) * coefficient) := by
  obtain ⟨J, fj, c, detect⟩ := free_cuts G
  let v : Fin r → J → ℤ := fun i j => (c j (T i)).toAdd
  refine ⟨J, fj, v, finite_ray_iff_free_cuts c detect T, ?_⟩
  intro linear w a nw finite z u coefficient
  exact (FixedCone.ofFreeCuts (m := m) w a nw T c detect
    (cutSupport_sign v linear) finite z u coefficient rfl).regular

end Q473Plus.Volume
