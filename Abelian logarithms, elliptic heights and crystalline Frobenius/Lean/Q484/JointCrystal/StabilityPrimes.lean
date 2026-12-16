import Q484.JointCrystal.Stability
import Q484.Stopping.Minor
namespace Q484.JointCrystal
variable {I J D : Type} [Fintype I]
theorem stable_of_many_primes (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (X : Submodule ℂ (I → ℂ)) (v : J → I → ℤ) (a : D → I → ℤ)
    (T : I → I → ℤ)
    (gen : X = Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (eqs : ∀ y, y ∈ X ↔ ∀ d, ∑ i, (a d i : ℂ) * y i = 0)
    (stable : ∀ p ∈ S, ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (T i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p))
    (small : ∀ d j, |∑ i, a d i * (∑ l, T i l * v j l)| < ((2 : ℤ) ^ S.card)) :
    ∀ y ∈ X, (fun i => ∑ l, (T i l : ℂ) * y l) ∈ X := by
  have vanish (d : D) (t : J) : ∑ i, a d i * v t i = 0 := by
    have ht : (fun i => (v t i : ℂ)) ∈ X := by
      rw [gen]
      exact Submodule.subset_span ⟨t, rfl⟩
    have h := (eqs _).mp ht d
    exact_mod_cast h
  have lift (d : D) (j : J) : ∑ i, a d i * (∑ l, T i l * v j l) = 0 := by
    by_contra hn
    have hs := small d j
    have hbound := Q484.Stopping.stopping_prime_product _ hn S hp (by
      intro p hps
      obtain ⟨c, hc⟩ := stable p hps j
      have hz : ((∑ i, a d i * (∑ l, T i l * v j l) : ℤ) : ZMod p) = 0 := by
        simp only [Int.cast_sum, Int.cast_mul]
        trans ∑ i, (a d i : ZMod p) * (∑ t ∈ c.support, c t * (v t i : ZMod p))
        · exact Finset.sum_congr rfl fun i _ => congrArg ((a d i : ZMod p) * ·) (hc i)
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro t _
        have h : (∑ i, (a d i : ZMod p) * (v t i : ZMod p)) = 0 := by
          simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
            congrArg (fun n : ℤ => (n : ZMod p)) (vanish d t)
        trans c t * (∑ i, (a d i : ZMod p) * (v t i : ZMod p))
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
        rw [h, mul_zero]
      have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      simpa using hd)
    have hcast : (2 : ℤ) ^ S.card ≤ |∑ i, a d i * (∑ l, T i l * v j l)| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hbound
    exact (not_lt_of_ge hcast) hs
  let F : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun y i => ∑ l, (T i l : ℂ) * y l
      map_add' := by intros; ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r y
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _ }
  suffices X ≤ X.comap F from fun _ hy => this hy
  conv_lhs => rw [gen]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply (eqs _).mpr
  intro d
  change ∑ i, (a d i : ℂ) * (∑ l, (T i l : ℂ) * (v j l : ℂ)) = 0
  exact_mod_cast lift d j

end Q484.JointCrystal

