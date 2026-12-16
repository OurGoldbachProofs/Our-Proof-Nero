import Q484.Mixed.Points
import Q484.Mixed.Kummer
import Q484.Readout.Kummer

namespace Q484.Mixed
open Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (A : AbelianVariety K) (Idx : Type u)

/-- Rémond's inclusion over the N-torsion field, with the same element
acting simultaneously on the marked row and every pure column. -/
theorem mixed_row_orbit {J : Type*} {N ℓ c : ℕ} [NeZero N]
    (hd : ℓ ∣ N) (hc : c.Coprime ℓ)
    (R : A.points × Additive (Idx → Kˣ))
    (Q : productPoints A Idx L) (hQ : N • Q = extendMarked A Idx R)
    (label : (J → ZMod N) →+ productPoints A Idx L)
    (small : (J → ZMod ℓ) →+ productPoints A Idx L)
    (onto : ∀ t, N • t = 0 → ∃ v, label v = t)
    (inj : Function.Injective small)
    (compat : ∀ a : J → ℕ, (N / ℓ) • label (fun i => (a i : ZMod N)) =
      small (fun i => (a i : ZMod ℓ)))
    (divisible : ∀ n : ℕ, 0 < n → ∀ v : productPoints A Idx L, ∃ t, n • t = v)
    (remond : ∀ t : productPoints A Idx L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A Idx L, N • y = 0 → act A Idx σ y = y) ∧
      act A Idx σ Q = Q + c • t)
    (u : J → ZMod ℓ) :
    ∃ σ : L ≃ₐ[K] L, ∃ v : J → ZMod N,
      (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u ∧
      ∀ (j : ℕ) (w : J → ZMod N) (S : J → J → ZMod N),
        act A Idx σ (j • Q + label w) = j • Q + label (w + j • v) ∧
        ∀ i, act A Idx σ (label (S i)) = label (S i) := by
  have hN := NeZero.pos N
  obtain ⟨b, hb, hcb⟩ := Criterion.kummer_coprime hc (small u)
    (kummer_label_torsion small u)
  obtain ⟨t, ht⟩ := divisible (N / ℓ)
    (Nat.div_pos (Nat.le_of_dvd hN hd) (Nat.pos_of_dvd_of_pos hd hN)) b
  have htN : N • t = 0 := (Criterion.kummer_division hd t).symm.trans (by rw [ht, hb])
  obtain ⟨σ, fixed, shift⟩ := remond t htN
  obtain ⟨v, hv⟩ := onto _ (act_division A Idx σ R Q N hQ)
  rw [shift, add_sub_cancel_left] at hv
  refine ⟨σ, v, inj ?_, ?_⟩
  · rw [← kummer_label_cast hd label small compat v, hv, smul_comm, ht, hcb]
  intro j w S
  refine ⟨?_, fun i => fixed _ (kummer_label_torsion label _)⟩
  rw [map_add, map_nsmul, shift, fixed _ (kummer_label_torsion label w),
    map_add, map_nsmul, hv]
  have hj : j • (Q + c • t) = j • Q + j • (c • t) := smul_add j Q (c • t)
  rw [hj]
  ac_rfl

end Q484.Mixed

