import Q484.Criterion.Kummer
import Q484.Readout.Residue

namespace Q484.Mixed

/-- Rémond's fixed multiplier is absorbed at the label level.
Only its coprimality to the selected prime is needed. -/
theorem scaled_residue_lift {J : Type*} {N ℓ c : ℕ} [NeZero ℓ]
    (hd : ℓ ∣ N) (hc : c.Coprime ℓ) (u : J → ZMod ℓ) :
    ∃ w : J → ZMod N, (fun i => ZMod.castHom hd (ZMod ℓ) ((c • w) i)) = u := by
  have hu : ℓ • u = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  obtain ⟨b, _, hcb⟩ := Criterion.kummer_coprime hc u hu
  refine ⟨fun i => ((b i).val : ZMod N), ?_⟩
  funext i
  rw [Pi.smul_apply, map_nsmul, map_natCast, ZMod.natCast_zmod_val]
  exact congrFun hcb i

end Q484.Mixed
