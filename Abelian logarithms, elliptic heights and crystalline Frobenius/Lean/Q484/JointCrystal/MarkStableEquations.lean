import Q484.Stopping.Saturated
import Q484.Stopping.ModMovement
import Q484.Stopping.MovedCount

namespace Q484.JointCrystal
open Q484.Stopping

open Finset
open scoped Classical

variable {κ : Type*} [Fintype κ]

/-- L1244–45. One integer detects movement of the full modular equation space via an
integral solution for every prime outside its prime divisors. -/
private theorem equationMovement (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M b : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b) :
    ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ 2 ^ b ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ¬ p ∣ D.natAbs →
      ∃ x ∈ equationSpace (ZMod p) F,
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ equationSpace (ZMod p) F := by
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
  · intro p _ h
    refine ⟨fun i => ((B j : κ → ℤ) i : ZMod p), ?_, ?_⟩
    · rw [equationSpace_iff]
      intro f hf
      rw [integralForm_int_cast, hj f hf, Int.cast_zero]
    intro hmem
    have hw := (equationSpace_iff _ _ _).mp hmem g hg
    have he : (A.map (Int.castRingHom (ZMod p))).mulVec (fun i => ((B j : κ → ℤ) i : ZMod p)) =
        fun i => (A.mulVec (B j) i : ZMod p) := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    rw [he, integralForm_int_cast] at hw
    apply h
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw)

theorem stable_equations (A : Matrix κ κ ℤ) (F : Set (κ → ℤ)) (R M b : ℕ)
    (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hs : b < S.card)
    (stable : ∀ p ∈ S, ∀ [Fact p.Prime], ∀ x ∈ equationSpace (ZMod p) F,
      (A.map (Int.castRingHom (ZMod p))).mulVec x ∈ equationSpace (ZMod p) F) :
    ∀ x ∈ equationSpace ℂ F, (A.map (Int.castRingHom ℂ)).mulVec x ∈ equationSpace ℂ F := by
  intro x hx
  by_contra hn
  obtain ⟨D, hd, hbound, move⟩ := equationMovement F A (A.map (Int.castRingHom ℂ)).mulVecLin
    (by intro v; funext i; simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct])
    ⟨x, hx, hn⟩ R M b hR hA hsize
  have h := stopping_prime_product D hd S hp (by
    intro p hps
    letI : Fact p.Prime := ⟨hp p hps⟩
    by_contra hh
    obtain ⟨y, hy, hbad⟩ := move p hh
    exact hbad (stable p hps y hy))
  exact (not_lt_of_ge (h.trans hbound)) ((Nat.pow_lt_pow_right (by decide : 1 < 2)) hs)

end Q484.JointCrystal

