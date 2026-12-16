import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal IsUltrametricDist
set_option maxHeartbeats 2400000

theorem curveBoxVectorBound {K A G : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [DecidableEq K] [AddCommGroup A] [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (π : G →+ W.Point) (T : A →+ G) (inj : Function.Injective (π.comp T))
    (b : G → K) (add : ∀ P Q : G, π P ≠ 0 → π Q ≠ 0 →
      affineCoords W (π P) false ≠ affineCoords W (π Q) false →
      b (P+Q) = b P + b Q - curveBoxSlope W (π P) (π Q))
    (hx : ∀ t : A, t ≠ 0 → ‖affineCoords W (π (T t)) false‖ ≤ 1)
    (a : A) (ha : a ≠ 0) (n : ℕ) (hn : n • a = 0) (hp : ¬p ∣ n)
    (a' : A) (avoid : ∀ i : ℕ, i < n →
      a'+i•a ≠ 0 ∧ a'+i•a ≠ a ∧ a'+i•a ≠ -a) :
    ‖b (T a)‖ ≤ 1 := by
  have unit : ‖(n : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
  have nz (t : A) (ht : t ≠ 0) : π (T t) ≠ 0 :=
    fun e => ht (inj (e.trans (map_zero (π.comp T)).symm))
  have step (t : A) (ht : t ≠ 0) (ne : t ≠ a) (neg : t ≠ -a) :
      ‖b (T t) + b (T a) - b (T (t+a))‖ ≤ 1 := by
    have diff : π (T t) ≠ π (T a) := fun e => ne (inj e)
    have opp : π (T t) ≠ -π (T a) := fun e => neg (inj (e.trans (map_neg (π.comp T) a).symm))
    obtain ⟨sep,_,ch,_⟩ := curveBoxShortChord W h₁ h₂ h₃ _ _ (nz t ht) (nz a ha) diff opp
    rw [map_add,add _ _ (nz t ht) (nz a ha) sep,sub_sub_cancel]
    have hs := hx (t+a) (fun e => neg (eq_neg_of_add_eq_zero_left e))
    rw [map_add,map_add] at hs
    have eq : curveBoxSlope W (π (T t)) (π (T a)) ^ 2 =
        affineCoords W (π (T t) + π (T a)) false + affineCoords W (π (T a)) false +
          affineCoords W (π (T t)) false := by
      rw [ch]
      unfold curveBoxSlope
      ring
    have hsq : ‖curveBoxSlope W (π (T t)) (π (T a))‖^2 ≤ 1 := by
      rw [← norm_pow,eq]
      exact (norm_add_le_max _ _).trans (max_le
        ((norm_add_le_max _ _).trans (max_le hs (hx a ha))) (hx t ht))
    nlinarith
  have walk (i : ℕ) (hi : i ≤ n) : ‖b (T a') + (i : K)*b (T a) - b (T (a'+i•a))‖ ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨ht,ne,neg⟩ := avoid i hi
      have h := (norm_add_le_max _ _).trans (max_le (ih (by omega)) (step _ ht ne neg))
      rw [Nat.cast_succ,succ_nsmul,← add_assoc a']
      convert h using 2
      ring
  have result := walk n le_rfl
  rw [hn,add_zero,add_sub_cancel_left,norm_mul,unit,one_mul] at result
  exact result

end Q484.JointCrystal
