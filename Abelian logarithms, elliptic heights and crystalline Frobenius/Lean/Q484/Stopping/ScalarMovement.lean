import Q484.Stopping.Saturated
import Q484.Stopping.ModMovement
import Q484.Stopping.MovedCount

namespace Q484.Stopping

open Finset
open scoped Classical

variable {κ : Type*} [Fintype κ]

/-- L1244–45. One integer detects movement of the image of the actual
integral solution lattice for every prime outside its prime divisors. -/
theorem scalarMovement (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M b : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b) :
    ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ 2 ^ b ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ D.natAbs →
      ∃ x ∈ reducedEquationLattice p F,
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ reducedEquationLattice p F := by
  let L : Submodule ℤ (κ → ℤ) :=
    { carrier := {x | ∀ f ∈ F, ∑ i, f i * x i = 0}
      zero_mem' := by intro f _; simp
      add_mem' := by
        intro x y hx hy f hf
        simp only [Pi.add_apply, mul_add, sum_add_distrib, hx f hf, hy f hf, add_zero]
      smul_mem' := by
        intro a x hx f hf
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (f _) a, ← Finset.mul_sum,
          hx f hf, mul_zero] }
  have hL : ∀ x, x ∈ L ↔ ∀ f ∈ F, ∑ k, f k * x k = 0 := fun _ => Iff.rfl
  obtain ⟨n,m,hd,B,hB⟩ := saturatedBasis F L R hL hR
  obtain ⟨j,hj,g,hg,hne⟩ := integral_movement_witness F A T hT
    (fun i => (B i : κ → ℤ)) (saturatedSpan F L hL B) hm
  refine ⟨_, hne, ?_, ?_⟩
  · have hgb (i : κ) : |g i| ≤ (R : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hR g hg i
    have he := movement_scalar_bound A g (B j) R _ M hgb (hB j) hA
    rw [← Int.natCast_natAbs] at he
    have hc : (Fintype.card κ : ℤ) * (R * ((Fintype.card κ : ℤ) *
        (M * ((n.factorial : ℤ) * (R : ℤ) ^ n * m)))) ≤ (2 : ℤ)^b := by
      exact_mod_cast hsize n m hd
    exact_mod_cast he.trans hc
  · intro p hp h
    letI : Fact p.Prime := ⟨hp⟩
    exact reduced_movement p F A (B j) g hj hg h

theorem scalarMovement_half (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M b : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b)
    (pool : Finset ℕ) (hp : ∀ p ∈ pool, p.Prime) (hc : 2 * b ≤ pool.card) :
    ∃ t : Finset ℕ, t ⊆ pool ∧ pool.card ≤ 2 * t.card ∧ pool.card - b ≤ t.card ∧
      ∀ p ∈ t, ∃ x ∈ reducedEquationLattice p F,
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ reducedEquationLattice p F := by
  obtain ⟨D,hD,hd,hmv⟩ := scalarMovement F A T hT hm R M b hR hA hsize
  let bad := fun p : ℕ => p ∣ D.natAbs
  have hb : (pool.filter bad).card ≤ b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (stopping_prime_product D hD _ (fun p h => hp p (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)).trans hd
  have he := card_filter_add_card_filter_not (s := pool) bad
  refine ⟨pool.filter (fun p => ¬ bad p), filter_subset _ _, by omega, by omega, ?_⟩
  intro p h
  exact hmv p (hp p (mem_filter.mp h).1) (mem_filter.mp h).2

theorem scalarMovement_group (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M b : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b)
    (pool : Finset ℕ) (hp : ∀ p ∈ pool, p.Prime)     (hc : 2 * b ≤ pool.card) (hne : pool.Nonempty)
    {G : Type*} [Group G] [Fintype G] {X : ℕ → Type*} [∀ p, MulAction G (X p)]
    (W : ∀ p, X p)
    (hlocal : ∀ p ∈ pool, (∃ x ∈ reducedEquationLattice p F,
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ reducedEquationLattice p F) →
        ∃ g : G, g • W p ≠ W p) :
    ∃ t : Finset ℕ, t.Nonempty ∧ t ⊆ pool ∧ pool.card ≤ 2 * t.card ∧
      (∀ p ∈ t, ∃ x ∈ reducedEquationLattice p F,
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ reducedEquationLattice p F) ∧
      (∀ p ∈ t, (univ : Finset G).card ≤
        2 * (univ.filter (fun g : G => ¬ g • W p = W p)).card) := by
  obtain ⟨D,hD,hd,hmv⟩ := scalarMovement F A T hT hm R M b hR hA hsize
  have hpool := card_pos.mpr hne
  have good (p : ℕ) (h : p ∈ pool) (hn : (D : ZMod p) ≠ 0) :=
    hmv p (hp p h) (by
      intro hdv
      apply hn
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      apply Int.natAbs_dvd_natAbs.mp
      simpa using hdv)
  obtain ⟨t,ht,hsub,hcard,hgood,hmove⟩ := moved_scalar_count W D hD b hd pool hp
    (by omega) (fun p h hn => hlocal p h (good p h hn))
  exact ⟨t, ht, hsub, by omega, fun p h => good p (hsub h) (hgood p h), hmove⟩

end Q484.Stopping

