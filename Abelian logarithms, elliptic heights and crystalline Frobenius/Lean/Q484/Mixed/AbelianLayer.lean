import Q484.AddGauss.Series
import Q484.Local.ReceivingCorrection

namespace Q484.Mixed
open Q484.AddGauss Q484.Local
noncomputable section

variable {L : Type} [NontriviallyNormedField L] {d : ℕ}

abbrev degreeFiber (d h : ℕ) :=
  ↥((fun m : Fin d → ℕ => ∑ i, m i) ⁻¹' ({h} : Set ℕ))

def degreeFiberFintype (d h : ℕ) : Fintype (degreeFiber d h) := by
  let encode : degreeFiber d h → Fin d → Fin (h+1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((Finset.single_le_sum
      (f := m.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (show (∑ j, m.val j) = h from m.property).le)⟩
  have : Finite (degreeFiber d h) := Finite.of_injective encode (by
    intro m n he
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i)))
  exact Fintype.ofFinite _

def abelianLayer (b : (Fin d → ℕ) → L) (z : Fin d → L) (h : ℕ) : L :=
  ∑' m : degreeFiber d h, b m.val * ∏ i, z i ^ m.val i

theorem abelianLayer_hasSum [CompleteSpace L] (b : (Fin d → ℕ) → L)
    (z : Fin d → L) {a : L}
    (hs : Summable (fun m => ‖b m * ∏ i, z i ^ m i‖))
    (ha : a = ∑' m, b m * ∏ i, z i ^ m i) :
    HasSum (abelianLayer b z) a := by
  rw [ha]
  exact hs.of_norm.hasSum.tsum_fiberwise (fun m : Fin d → ℕ => ∑ i, m i)

theorem abelianLayer_bound [IsUltrametricDist L] (b : (Fin d → ℕ) → L)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hb : ∀ m, ‖b m‖ * r ^ (∑ i, m i) ≤ B)
    (z : Fin d → L) (hz : ‖z‖ ≤ r / 2) (h : ℕ) :
    ‖abelianLayer b z h‖ ≤ B * (1/2 : ℝ)^h := by
  letI := degreeFiberFintype d h
  unfold abelianLayer
  rw [tsum_fintype]
  apply receiving_sum IsUltrametricDist.norm_add_le_max _ (by positivity)
  intro m
  refine (series_term_bound b hr hb z m.val).trans ?_
  rw [show (∑ i, m.val i) = h from m.property]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hB
  exact (div_le_iff₀ hr).mpr (by linarith)

theorem abelianLayer_gauss [CompleteSpace L] [IsUltrametricDist L]
    (b : (Fin d → ℕ) → L) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hb : ∀ m, ‖b m‖ * r ^ (∑ i, m i) ≤ B)
    (z : Fin d → L) (hz : ‖z‖ ≤ r / 2) {a : L}
    (ha : a = ∑' m, b m * ∏ i, z i ^ m i) :
    HasSum (abelianLayer b z) a ∧ ∀ h, ‖abelianLayer b z h‖ ≤ B * (1/2 : ℝ)^h :=
  ⟨abelianLayer_hasSum b z (summable_norm_series b hr hb z (by linarith)) ha,
    abelianLayer_bound b hr hB hb z hz⟩

end
end Q484.Mixed
